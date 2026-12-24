import Refine.Glaze.Statement.Relayed
import Refine.Glaze.Witness.Reach.Path
import Refine.Glaze.Proof.Reasons.Run
/-! # Rounds of the coordinator -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Relay
theorem each_mem {Q σ τ α I : Type} {A : Q → Type} {h : (x : Q) → σ → PMF (A x × σ)} (view : I → σ → τ) (P : σ → Prop) (R : I → τ → α → τ → Prop) :
    ∀ {n} (ι : Fin n → I) (f : Fin n → Prog Q A α), Injective ι → ∀ s₀, (∀ j s, P s → view (ι j) s = view (ι j) s₀ →
      ∃ r ∈ (lawWith h (f j) s).support, P r.2 ∧ R (ι j) (view (ι j) s) r.1 (view (ι j) r.2) ∧ ∀ l ≠ ι j, view l r.2 = view l s) →
    ∀ s, P s → (∀ j, view (ι j) s = view (ι j) s₀) → ∃ r ∈ (lawWith h (Common.each n f) s).support, P r.2 ∧
      (∀ j, R (ι j) (view (ι j) s₀) (r.1 j) (view (ι j) r.2)) ∧ ∀ l, (∀ j, l ≠ ι j) → view l r.2 = view l s
  | 0, _, _, _, _, _, s, p, _ => ⟨(Fin.elim0, s), Common.mem_lawWith_pure.2 rfl, p, nofun, fun _ _ => rfl⟩
  | n + 1, ι, f, inj, s₀, step, s, p, e => by
    obtain ⟨⟨a, s₁⟩, h1, p1, r1, f1⟩ := step 0 s p (e 0)
    have ne (j : Fin n) : ι j.succ ≠ ι 0 := fun c => (Fin.succ_ne_zero j) (inj c)
    obtain ⟨⟨v, s₂⟩, h2, p2, r2, f2⟩ := each_mem view P R (fun j => ι j.succ) (fun j => f j.succ) (fun a b c => Fin.succ_injective _ (inj c)) s₀
      (fun j => step j.succ) s₁ p1 fun j => (f1 _ (ne j)).trans (e _)
    refine ⟨(Fin.cons a v, s₂), Common.mem_lawWith_seq.2 ⟨_, h1, Common.mem_lawWith_seq.2 ⟨_, h2, Common.mem_lawWith_pure.2 rfl⟩⟩, p2, fun j => ?_,
      fun l hl => (f2 l fun j => hl _).trans (f1 l (hl 0))⟩
    refine Fin.cases ?_ r2 j
    rw [f2 _ fun j => (ne j).symm, ← e 0]; exact r1

variable {Y : Setup} {K : Funs Y} {g : Y.Tables} {pub : Public × Pair} {dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G}
  {S : Finset (Party Y.ρ)} {id : B32} {M : Bytes}
theorem call_past {Γ} {A B : Session} (e : A.id = B.id ∧ A.M = B.M ∧ A.set = B.set ∧ A.blocks = B.blocks ∧ A.b = B.b) {n} (hk : 10 ≤ n → A.k = B.k)
    (h : ∀ m < n, ∀ j ∈ A.set, A.out m j = B.out m j) (i) (small : Γ.perBlock = Y.ρ.K ∧ Γ.cells = 1536 ∧ Γ.bits = 10) :
    asked (A.call Γ i n) = asked (B.call Y.sizes i n) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have al (m) (hm : m < n) : A.all m = B.all m := by rw [Session.all, Session.all, ← e3]; exact List.map_congr_left (h m hm)
  have hd : A.head = B.head := by rw [Session.head, e1, e5]; rfl
  have sc (x) : sumCells Γ x = sumCells Y.sizes x := by
    have a : Y.sizes.perBlock = Y.ρ.K := rfl
    have b : Y.sizes.cells = 1536 := show 6 * 256 = 1536 by norm_num
    have c : Y.sizes.bits = 10 := rfl
    simp only [sumCells, small, a, b, c]
  match n with
  | 0 => simp only [Session.call, asked, e1, e3, e4]
  | 1 | 2 | 4 | 5 | 6 => simp only [Session.call, asked]; rw [al _ (by omega)]
  | 3 => simp only [Session.call, asked, e4, small]; rw [al _ (by omega)]; rfl
  | 7 => simp only [Session.call, asked, hd]
  | 8 => simp only [Session.call, asked, hd, e2, Session.sums, sc]; rw [al _ (by omega)]
  | 9 => simp only [Session.call, asked, hd]; rw [al _ (by omega)]
  | 10 =>
    simp only [Session.call, asked, hd, hk le_rfl, ← e3]
    exact congrArg _ (congrArg _ (List.flatMap_congr fun j hj => by rw [Session.sent, Session.sent, h 9 (by omega) j hj, hk le_rfl]))
  | n + 11 =>
    simp only [Session.call, asked, hd, ← e3]
    exact congrArg _ (congrArg _ (List.flatMap_congr fun j hj => by rw [h 10 (by omega) j hj]))
/-- The step of member i on the request x. -/
def Steps (K : Funs Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (S : Finset (Party Y.ρ)) (B : ℕ) (x : Request) (i : Party Y.ρ) (σ : Signer) (r : Option Bytes) (σ' : Signer) : Prop :=
  ∃ (seed : B32) (f : Flow) (y : Except Abort Bytes), (¬ Reach.Tailed x → f = fun _ => 0) ∧ r = y.toOption ∧
    σ.step (programsFor (K.X g B) (dealt i) i S f) (Y.numbers (K.X g B) (dealt i).1) (keyFor (K.X g B) (dealt i) i S) (x.call (str seed)) = some (y, σ')
/-- At most the block 0 of the pool is answered. -/
def Kept₈ (g : Y.Tables) (pub : Public × Pair) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G) (id : B32) (s : Hosted Y) : Prop := Reach.Followed g dealt pub s ∧ ∀ a ∈ s.answered, a = (str id, 0)
theorem runs_mem {i x seed B σ s r} (h : r ∈ (runs K g dealt i S x seed B σ s).support) (ok : r.2.broke = false) :
    Steps K g dealt S B x i σ r.1 (r.2.signers i S) ∧ (∀ l ≠ i, r.2.signers l S = s.signers l S) ∧ r.2.ideal = s.ideal ∧ r.2.asked = s.asked ∧
      ∀ a ∈ r.2.answered, a ∈ s.answered ∨ ∃ m, x = .answer m ∧ a = (m.take 32, blockIn m) := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  rcases v with _ | ⟨y, σ'⟩
  · cases ok
  refine ⟨?_, fun l hl => by simp [hl], rfl, rfl, fun a ha => ?_⟩
  · cases x
    case commit =>
      obtain ⟨f, hf⟩ := Reach.overTail_support hv
      exact ⟨seed, f, y, fun n => (n rfl).elim, rfl, by simpa using hf⟩
    all_goals exact ⟨seed, _, y, fun _ => rfl, rfl, by simpa using ((PMF.mem_support_pure_iff _ _).1 hv).symm⟩
  · cases x <;> cases y <;> first | exact .inl ha | exact (List.mem_cons.1 ha).symm.imp_right fun e => ⟨_, rfl, e⟩
variable (all : ∀ {s y r}, Reach.Followed g dealt pub s → r ∈ (host K g dealt y s).support → Reach.Followed g dealt pub r.2) (hS : ∀ i ∈ S, HasSigner i S)
include all hS
/-- A round after the first. -/
theorem round_mem (Q : 1 ≤ Y.n.Qs) (x : Party Y.ρ → Request) (hx : ∀ i, ¬ (x i matches .start _))
    (ha : ∀ i m, x i = .answer m → (m.take 32, blockIn m) = (str id, 0)) {s} (h : Kept₈ g pub dealt id s) :
    ∃ r ∈ (lawWith (host K g dealt) (forMembers (Γ := Y.G) S none fun i => call (R := Replies Y) (.inr (.send i S (x i)))) s).support,
      Kept₈ g pub dealt id r.2 ∧ ∀ i ∈ S, Steps K g dealt S 0 (x i) i (s.signers i S) (r.1 i) (r.2.signers i S) := by
  obtain ⟨r, a, b, c, -⟩ := each_mem (h := host K g dealt) (fun i s => s.signers i S) (Kept₈ g pub dealt id)
    (fun i σ r σ' => i ∈ S → Steps K g dealt S 0 (x i) i σ r σ') _root_.id
    (fun l => if l ∈ S then call (R := Replies Y) (.inr (.send l S (x l))) else pure none) injective_id s (fun i s ⟨m, an⟩ _ => by
      by_cases hi : i ∈ S
      swap; · exact ⟨(none, s), by rw [if_neg hi]; exact Common.mem_lawWith_pure.2 rfl, ⟨m, an⟩, fun c => (hi c).elim, fun _ _ => rfl⟩
      obtain ⟨r, hr⟩ := (host K g dealt (.inr (.send i S (x i))) s).support_nonempty
      have m' := all m hr
      have sound : r.2.broke = false := let ⟨⟨_, _, w⟩, _⟩ := m'; w.sound
      refine ⟨r, by rw [if_pos hi, Common.lawWith_call]; exact hr, ?_⟩
      rw [host, if_neg (not_not.2 (hS i hi))] at hr
      obtain ⟨seed, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
      have : ∃ l, r ∈ (runs K g dealt i S (x i) seed 0 (s.signers i S) { s with approved := l }).support := by
        have ha := ha i
        have hx := hx i
        revert hr ha hx
        cases x i <;> intro hr ha hx <;> first | exact (hx rfl).elim | exact ⟨_, hr⟩ | skip
        dsimp only at hr
        rw [if_pos ((Finset.card_le_one_iff_subset_singleton.2 ⟨(str id, 0), fun a c => ?_⟩).trans Q)] at hr
        · exact ⟨_, hr⟩
        · rcases Finset.mem_insert.1 c with c | c
          exacts [Finset.mem_singleton.2 (c.trans (ha _ rfl)), Finset.mem_singleton.2 (an a (List.mem_toFinset.1 c))]
      obtain ⟨l, hr⟩ := this
      obtain ⟨a, b, -, -, d⟩ := runs_mem hr sound
      exact ⟨⟨m', fun z hz => (d z hz).elim (an z) fun ⟨m, e, e'⟩ => e'.trans (ha i m e)⟩, fun _ => a, b⟩) s h fun _ => rfl
  exact ⟨r, a, b, c⟩
/-- The first round, with the coins u. -/
theorem start_mem (caps : 1 * Y.ρ.K ≤ Y.n.Qa ∧ Y.ρ.N ≤ Y.Qr) {m} (op : opening₁ S m = some (id, 1)) {p u} (hu : u ∈ (Glaze.Game.Coins.deal (Γ := Y.G) p).support)
    (hp : p.set = S ∧ p.blocks = 1 ∧ p.taken = ∅ ∧ p.shares = none) {s} (h : Kept₈ g pub dealt id s) (c : s.ideal.coins id = some p) (e : s.asked = []) :
    ∃ r ∈ (lawWith (host K g dealt) (forMembers (Γ := Y.G) S none fun i => call (R := Replies Y) (.inr (.send i S (.start m)))) s).support,
      Kept₈ g pub dealt id r.2 ∧ ∀ i ∈ S, Steps K g dealt S 1 (.start m) i
        { s.signers i S with coins := some (delivered g dealt (K.X g 1) i S id 1 (u · i)) } (r.1 i) (r.2.signers i S) := by
  let T (s : Hosted Y) : Finset (Party Y.ρ) := (s.ideal.coins id).elim ∅ (·.taken)
  obtain ⟨r, a, b, c, -⟩ := each_mem (h := host K g dealt) (fun i s => (s.signers i S, i ∈ T s))
    (fun s => Kept₈ g pub dealt id s ∧ s.asked = .replicate (T s).card (id, 1) ∧ ∃ q ∈ s.ideal.coins id, q.set = S ∧ q.blocks = 1 ∧
      u ∈ (q.shares.elim q.deal pure).support)
    (fun i σ r σ' => i ∈ S → Steps K g dealt S 1 (.start m) i { σ.1 with coins := some (delivered g dealt (K.X g 1) i S id 1 (u · i)) } r σ'.1) _root_.id
    (fun l => if l ∈ S then call (R := Replies Y) (.inr (.send l S (.start m))) else pure none) injective_id s (fun i t ⟨⟨mi, an⟩, ak, q, hq, q1, q2, q3⟩ ev => by
      by_cases hi : i ∈ S
      swap; · exact ⟨(none, t), by rw [if_neg hi]; exact Common.mem_lawWith_pure.2 rfl, ⟨⟨mi, an⟩, ak, q, hq, q1, q2, q3⟩, fun c => (hi c).elim, fun _ _ => rfl⟩
      have Tq : T t = q.taken := by simp only [T, show t.ideal.coins id = _ from hq, Option.elim_some]
      have free : i ∉ q.taken := by
        have := (Prod.mk.inj ev).2
        rw [Tq] at this
        simp only [_root_.id, T, c, Option.elim_some, hp.2.2.1, Finset.notMem_empty] at this
        exact this.mp
      let z : Ideal Y.G := { t.ideal with coins := update t.ideal.coins id (some { q with taken := insert i q.taken, shares := some u }) }
      obtain ⟨r, hr⟩ := (runs K g dealt i S (.start m) 0 1 { t.signers i S with coins := some (delivered g dealt (K.X g 1) i S id 1 (u · i)) }
        { t with ideal := z, asked := (id, 1) :: t.asked }).support_nonempty
      have hr' : r ∈ (host K g dealt (.inr (.send i S (.start m))) t).support := by
        rw [host, if_neg (not_not.2 (hS i hi))]
        refine (PMF.mem_support_bind_iff _ _ _).2 ⟨0, PMF.mem_support_uniformOfFintype _, ?_⟩
        simp only [op]
        rw [if_pos (And.intro ?a ?b), if_neg one_ne_zero]
        · refine (PMF.mem_support_bind_iff _ _ _).2 ⟨(some (u · i), z), ?_, hr⟩
          simp only [ideal₂, show t.ideal.coins id = _ from hq, q1, q2, hi, free, not_false_eq_true, and_self, if_true]
          exact (PMF.mem_support_bind_iff _ _ _).2 ⟨u, q3, (PMF.mem_support_pure_iff _ _).2 (by simp only [z, q1, q2])⟩
        case a =>
          rw [Finset.sum_eq_single (id, 1) (fun b hb n => (n ((Finset.mem_insert.1 hb).elim _root_.id fun e =>
            List.eq_of_mem_replicate (ak ▸ List.mem_toFinset.1 e))).elim) (by simp)]
          exact caps.1
        case b =>
          rw [ak, List.length_replicate, Tq]
          exact ((Finset.card_lt_univ_of_notMem free).trans_eq (Fintype.card_fin _)).trans_le caps.2
      have m' := all mi hr'
      obtain ⟨a, b, d1, d2, d⟩ := runs_mem hr (let ⟨⟨_, _, w⟩, _⟩ := m'; w.sound)
      have T' : T r.2 = insert i q.taken := by simp only [T, d1, z, update_self, Option.elim_some]
      refine ⟨r, by rw [if_pos hi, Common.lawWith_call]; exact hr', ⟨⟨m', fun y hy => (d y hy).elim (an y) fun ⟨_, e, _⟩ => nomatch e⟩, ?_,
        { q with taken := insert i q.taken, shares := some u }, by rw [d1]; exact update_self .., q1, q2, (PMF.mem_support_pure_iff _ _).2 rfl⟩, fun _ => a, fun l hl => ?_⟩
      · rw [d2, T', Finset.card_insert_of_notMem free, ak, Tq]; rfl
      · rw [b l hl, T', Tq, Finset.mem_insert, or_iff_right (show ¬ l = i from hl)]) s
    ⟨h, by simp [T, c, hp.2.2.1, e], p, c, hp.1, hp.2.1, by rw [hp.2.2.2]; exact hu⟩ fun _ => rfl
  exact ⟨r, a, b.1, c⟩
end Relay

end Refine.Glaze.Play
