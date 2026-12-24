import Refine.MoulinMajority.Proof.All
import Refine.MoulinMajority.Witness.Rounds
import MoulinMajority.Witness.NonzeroKeyOnBytes.Script
import MoulinMajority.Witness.SigningOnBytes.Ready
open Common Shared.Gauss Moulin.Proof MoulinMajority.Approvals
/-! # Key generation and a batch on the code's world -/
noncomputable section
namespace Refine.Moulin
section
open _root_.MoulinMajority
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Prep
variable {G : Setup} (X : Tables)
/-- The claim on a batch, with the reading of ready batches that its proof uses. -/
theorem batch_body (hG : Laid G) (hK : Sized X.K) (hw : System.Platform.numBits = 64) : BatchBody X (Sign.Ready (G := G)) := by
  refine fun share j key y x hs => ⟨⟨PartyAt X (either X) key x.share, fun S K task seed l ⟨ok', hj, ht⟩ hl => ?_,
    ⟨fun s k y _ l h hl => party_round hK h y hl.2.1, fun s y _ h => ended_round h y, fun s k y _ l h => h.elim⟩, fun s k l h hl => ?_,
    fun s h => by rw [disclose_late (by simp [show s.stage = _ from h])]; exact (spec_ok _).2 rfl⟩, fun task seed => (start_spec hG hw hs task seed).2⟩
  · have T : Sound (.batch S key K : MoulinMajority.Task G) := ⟨hG.ok, ok', hw⟩
    obtain ⟨At, hP, hB⟩ := either_programs X .live T ⟨S, K, rfl⟩
    refine spec_mono ((start_spec hG hw hs task seed).1 S K hP ok' hj ht l hl) fun r ⟨s, v, e, ⟨b1, b3, b4, b5⟩, s1, s2, ev⟩ => ?_
    rw [opening, batchRun_eq, start_eq X _ _ T (mem_partiesOf.2 (.inl hj)), if_pos (by simp [greeted])]
    exact ⟨s, v, e, ev, _, .inl ⟨At, _, hP, hB, ⟨⟨b1 ▸ hs.shared.2.2, (if_pos rfl).mpr ⟨s1, s2⟩, b3⟩, b5, b4⟩, rfl⟩⟩
  · obtain ⟨H, ⟨At, k, -, -, ⟨-, w, p, st, -⟩, rfl⟩ | ⟨κ, h, rfl⟩ | ⟨keep, word, told, o, -, ⟨own, st, h, -, rfl⟩ | ⟨st, h, -, rfl⟩⟩⟩ := h
    · have := (w.batch.attempts w.ch.group.sound).1
      refine spec_mono (disclose_early w st) fun r e => ?_
      rw [earlyK_end]
      by_cases n0 : H.l.n = 0
      · rw [if_neg fun c => c.2.1 n0]; rw [if_pos n0] at e; simpa using e
      · rw [if_pos ⟨by omega, n0, w.early.2.2.1, by simp⟩]; rw [if_neg n0] at e
        exact ⟨congrArg _ e.symm, by cases r <;> simp_all⟩
    · obtain ⟨o, st, -⟩ := h.outputs
      rw [disclose_late (by simp [st]), earlyK_end, if_neg (by simp)]; exact (spec_ok _).2 rfl
    · rw [disclose_late (by simp [st]), lateK_end X H l _ _ _ _ h.link.2.2.2]; exact (spec_ok _).2 rfl
    · rw [disclose_late (by simp [st]), lateK_end X H l _ _ _ _ h.link.2.2.2]; exact (spec_ok _).2 rfl
end
end Refine.Moulin
namespace Refine.Moulin.Honest
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte moulin_majority MoulinMajority.Witness MoulinMajority.Witness.More
open MoulinMajority.ByteMove MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.Sign
open MoulinMajority.Approvals (hashOf keyOf)
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Run.Ideal (code table seats seats_length at_seat code_key_rid code_batch_rid mark_zero mark_inj decode_short dg_mark home_zero)

/-- The tables of the code's world that hold the table g of the game on bytes. -/
def drawnOf (g : Wit.Tab kit) : Drawn := fun | .inl z => g (.inl (.inr (.inr z))) | .inr f => g (.inr (.inl f))
def tablesOf (g : Wit.Tab kit) : Tables := Tables.of kit ⟨0, fun _ => Classical.arbitrary _, 0, 0⟩ (drawnOf g)
theorem tab_of (g : Wit.Tab kit) : Fed.tab kit (fun (_ : Unit) _ => pure true) (tablesOf g) = g := by
  funext z
  rcases z with (e | e | z) | (f | e)
  exacts [e.elim, e.elim, rfl, rfl, e.elim]
theorem laid : Laid Tri := ⟨kit_ok'.1, fun ρ => by
  rcases ρ with _ | ρ
  · rw [trio_on_zero]; decide
  · rw [show Tri.members (ρ + 1) = ∅ from filter_eq_empty_iff.2 fun j _ => by rw [home_zero]; omega]; simp⟩
theorem fit_of (bits : System.Platform.numBits = 64) {g T₁ T₂ rid₁ rid₂ wd tb h L} (M : Mach2 g T₁ T₂ rid₁ rid₂ wd tb h L) :
    Fit' L (tablesOf tb) Sign.Ready (Sign.Signs (tablesOf tb)) := by
  have sz : Sized kit.K := ⟨fun d => show (List.ofFn d ++ List.replicate 1504 0).length = 1568 by rw [List.length_append, List.length_ofFn, List.length_replicate],
    fun a b _ => kit_ok'.2.2.2 a b, fun _ => Iff.rfl⟩
  obtain ⟨h1, h2, -, h5⟩ := party_all bits Tri (tablesOf tb) laid sz
  exact ⟨⟨bits, kit_ok', laid, sz, rfl, by simp [Reach], h1, h2, Sign.online _, batch_body _ laid sz bits, h5⟩, (tab_of tb).symm ▸ M.sound, M.core⟩

theorem short {parts : List Bytes} (a : parts.length ≤ 8) (b : ∀ p ∈ parts, p.length ≤ 65) : (MoulinMajority.encode parts).length < 2 ^ 60 := by
  refine (encode_length_le _ fun p u => (b p u).trans_lt ((show 65 < 2 ^ 7 by decide).trans (Nat.pow_lt_pow_right (by decide) (by decide)))).trans_lt ?_
  refine (List.sum_le_card_nsmul _ 400 fun x u => ?_).trans_lt (by simp; omega)
  obtain ⟨p, v, rfl⟩ := List.mem_map.1 u; have := b p v; omega
/-- The batch is ready at each party, after the key generation and the batch with these values. -/
theorem ready_at (room' : 768 ≤ kit.m) (bits : System.Platform.numBits = 64) {g : MoulinMajority.Oracles} {T δ r N κ₁ wd key} (he : KeyEarly T δ r N κ₁)
    (hl : KeyLate g T δ r N κ₁ wd 5 key) {Ky : ℕ → MoulinMajority.Vals}
    (hc : ∀ j, shareOf (firstLate g (.keygen 0) univ (keepK T δ r N κ₁ wd) (MoulinMajority.Witness.D (.keygen 0) T δ r N)) (keepK T δ r N κ₁ wd j) = MoulinMajority.curve 1 Ky (Tri.point j))
    {T' N' κ} (hb : BatchEarly key T' (fun _ => 0) batchReplies N' fun _ => κ) :
    ∃ (sid : Common.Dig) (tb' : Wit.Tab kit) (S : Sc) (_ : S.g = g) (L : Low2 Run.Below S.g (table sid)) (T₁ T₂ : MoulinMajority.Table Tri) (rid₂ wd : _)
      (p : Sit → MoulinMajority.ReadyBatch) (ν : Sit → Bytes) (parts : List Bytes) (f cl : Sit → ℕ) (nm' pk ro : _) (d₀ : Rl) (task : Bytes) (made : ℕ → Sit → Bytes),
    Mach2 S.g T₁ T₂ sid rid₂ wd tb' (table sid) L ∧ S.t = tb key ∧ S.N = 2 ∧ S.key = key ∧ S.fin = (fun j => some (p j)) ∧ S.sto = none ∧ S.before.length = 1 ∧
    (∀ j, S.own j .key = MoulinMajority.curve 1 Ky (Tri.point j) ∧ S.v j = MoulinMajority.curve 1 Ky (Tri.point j)) ∧ Keyed.Tied g key T' κ S.T S.B S.own p ∧
    (¬ Keying (MoulinMajority.encode parts) ∧ part (MoulinMajority.encode parts) 1 ≠ [4]) ∧
    (Talked (.keygen 0) 28 task Fin.val d₀.log (fun _ => []) made ∧ (∀ j : Sit, ∃ e ∈ d₀.t.2[j.val]?, e.party = j ∧ e.task = task) ∧ ∀ j, 3 ≤ cl j) ∧
    (S.Ok ∧ Lengths S.t ν (fun _ _ => []) ∧ (∀ n, Spread S.t n (S.B n)) ∧
      ∀ j, ∃ y, ⟨.start j (MoulinMajority.encode parts), some y⟩ ∈ d₀.log ∧ Said S.t 0 (ν j) (fun _ => []) {} j y) ∧
    At (tablesOf tb') Sign.Ready (Sign.Signs (tablesOf tb')) L ν (fun _ _ => []) parts f cl 100 false nm' pk ro 6 d₀ 91 19 ∅ := by
  obtain ⟨S₁, g₁, t₁, N₁, s₁, F₁, own₁, wide, k₁, hKy, -⟩ := Keyed.key_at he hl hc
  generalize (r 0).sid = sid at F₁
  have home : S₁.key.committee = 0 := k₁ ▸ hl.home
  obtain ⟨S₂, p, g₂, t₂, N₂, s₂, k₂, v₂, wd₂, κ₂, fin₂, F₂, own₂, tied⟩ := Keyed.batch_at g S₁.key S₁.v home hKy (k₁ ▸ hb)
  obtain ⟨S', eS⟩ : ∃ S' : Sc, S₂ = { S' with g := S₁.g } := ⟨S₂, set_g (g₂.trans g₁.symm)⟩
  obtain ⟨p₁, ok₁⟩ := F₁.ok
  obtain ⟨p₂, ok₂⟩ := F₂.ok
  subst eS
  set S₂ : Sc := { S' with g := S₁.g }
  let h := table sid
  obtain ⟨tab, L, M, Lg⟩ := machine_long S₁.g S₁.T S₂.T sid (Ideal.mark sid 100) S₁.wd h F₁.early.1 F₂.early.1 (g₁ ▸ wide) (by simp [Ideal.mark, List.ofFn_succ])
  have F := fit_of bits M
  set Ready := Sign.Ready (G := Tri)
  set Signs := Sign.Signs (G := Tri) (tablesOf tab)
  obtain ⟨pk, m₀, first, ky, c₀, room⟩ := M.first
  let data := rosterOf pk; let y := hashOf h "cohort" [data]
  have ly : y.length = 64 := hashOf_length ..
  obtain ⟨m₁, mv, c₁, kp₁⟩ := walks.1 _ S₁.g h L.toLow { pk := pk } m₀ ky rfl rfl
  obtain ⟨seeds, e₀⟩ := first_seeds first
  obtain ⟨d₁, r₁, mo₁, q₁, n₁⟩ := gate_committee F (d := ⟨({}, []), [], { seeds := seeds }⟩) (w := { pk := pk }) (m := m₀) ⟨0, .first seeds, e₀ ▸ tied_first seeds⟩ mv
  let w₁ : MoulinMajority.Wires Tri := { pk := pk, committees := [(0, data, y)] }
  have dk : MoulinMajority.decodeParts (MoulinMajority.encode (keyTask y)) = some (keyTask y) := decode_short (by simp [keyTask]) (by simp only [keyTask, List.forall_mem_cons, ly]; decide)
  obtain ⟨d₂, l, m₂, y₂, r₂, c₂, tr₂, fr, n₂, st₂⟩ := start_all F Lg (t := S₁.t) (parts := keyTask y) (z := ⟨[], [], [], []⟩) (s := MoulinMajority.GameState.init.2) (w := w₁)
    (Q := fun j n => n.keying = j ∧ (j = 0 → n.led = 0)) (fun j n q => by
      have ky' : Keying (MoulinMajority.encode (keyTask y)) := .inl (by rw [part, dk]; rfl)
      have j3 : j.val < 3 := j.2
      refine ⟨⟨by simp [show Tri.corrupt = ∅ from rfl], short (by simp [keyTask]) (by simp only [keyTask, List.forall_mem_cons, ly]; decide),
        fun _ => by omega, fun ld => ?_⟩, by simp [Count.after, ky', q.1], nofun⟩
      have := ld.2; rw [home_zero, trio_on_zero, show Tri.corrupt = ∅ from rfl, sdiff_empty] at this
      have := min_le_of_eq (mem_univ (⟨0, by decide⟩ : Sit)) this
      rw [q.2 (Nat.le_zero.1 this)]; decide) r₁ (c₁.trans c₀) (q₁ ▸ ⟨rfl, fun _ => rfl⟩)
    (fun _ => ⟨ky, rfl, .inl ⟨rfl, t₁⟩⟩) (fun _ => room.trans kp₁.1) (by simp) (by simp) dk F₁.kind.ok F₁.kind.old (fun _ => by rw [t₁]; rfl) (by simp)
    (by rw [t₁]; decide) (mo₁.tally (R := fun _ => False) (n := 0) (m := 1) ⟨le_rfl, nofun⟩ nofun)
  rw [q₁] at tr₂
  let ν (j : Sit) := (l j).nonce
  have ρ₁ : Run.ridOf ν h (keyTask y) = List.ofFn sid := (congrArg (fun c => List.ofFn (Ideal.mark sid c)) (code_key_rid _)).trans (by rw [mark_zero])
  let R₁ (n : ℕ) := Run.heard S₁.t (Run.at' S₁.t n) (S₁.B n) ν (Run.ridOf ν h (keyTask y)) (if n = 0 then some Fin.val else none)
  let A := S₁.on p₁ R₁ [] 3
  have pa₁ : passAt S₁.t = 23 := by rw [t₁]; rfl
  have okA : A.Ok := ok₁ R₁ [] 3 (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl fun j s of _ z => by
    rw [Sign.enter_make (ρ := 0) t₁, z rfl]
    have : ((⟨S₁.t, A.past (passAt S₁.t)⟩ : MoulinMajority.Transcript Tri).reply 1).sid = sid := by
      refine (congrArg (·.sid) (A.past_reply (passAt S₁.t) 0 (by omega))).trans ?_
      funext n; simp only [A, Sc.on, R₁, Run.heard, ρ₁]; rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [this, ← own₁]; rfl
  let nm' := Run.dgOf S₁.t ν S₁.B h (keyTask y) 27
  have P₁ : Passes (S := A) (tablesOf tab) Ready Signs L ν (keyTask y) Fin.val (fun j => w₁.links.length + j) 0 true nm' :=
    ⟨F, Lg, ⟨okA, .inl t₁, fun j => (fr j).2.2.2.2.2.2.2.2.2.2.1, fun i j e => by simpa [Fin.ext_iff] using e, fun _ => rfl,
      fun l r p m e y z a b c d mk u => M.make l r p m e y z a (b.trans t₁) (fun _ => c (by rw [show A.t = _ from t₁]; rfl)) (d.trans ρ₁) mk (pa₁ ▸ u), M.next⟩,
      fun z => by rw [sessionInput, dk]; exact congrArg (Ideal.mark sid) (code_key_rid _),
      fun n => by rw [show passAt A.t = 23 from pa₁, show A.sto = some 4 from s₁]; simp; omega, fun _ => rfl, by rw [part, dk]; exact show ([1] : Bytes) ≠ [4] by decide, fun _ => rfl⟩
  have mt₁ : Mates ν (fun j i => ((l j).sent i).1) (keyTask y) Fin.val A { w₁ with links := w₁.links ++ Ideal.seats.map l } := fun i =>
    ⟨l i, by
      show List.find? _ (Ideal.seats.map l) = _
      rw [Walk.find_seats _ _ _ i fun a => by by_cases e : a = i <;> simp [(fr a).1, (fr i).1, e, ν], if_pos (show i ∈ Ideal.seats from List.mem_finRange i)],
      (fr i).2.2.2.2.1.trans (Nat.zero_add _), fun t0 => ⟨(fr i).2.2.1, fun j ne => ⟨rfl, ((fr i).2.2.2.2.2.2.2.2.2.2.2 t0).2 j ne.symm⟩⟩⟩
  have fresh {parts c mk j} : Ent sid parts c mk j (lvl 0 ∅ j) { party := j, task := MoulinMajority.encode parts, online := false } := ⟨rfl, rfl, rfl, nofun, fun _ u => (u rfl).elim⟩
  obtain ⟨d₃, w₃, m₃, y₃, r₃, ⟨-, b₃, A₃, -, q₃⟩, g₃, n₃, hd₃⟩ := at_all (d₀ := d₂) (pk := pk) (ro := w₁.committees) (len := 3) (base := 4) P₁ ⟨d₂, _, m₂, y₂, r₂,
    mid_start (S := A) okA c₂ fr mt₁ rfl rfl rfl (by simp) ⟨by simp [MoulinMajority.GameState.init], fun e => by rw [show A.sto = _ from s₁] at e; cases e⟩ rfl,
    ⟨fun j => ⟨_, by rw [tr₂]; exact at_seat [] _ j, fresh⟩, fun i e a b => (b ⟨i, show i < 3 by simpa [tr₂, seats_length] using (List.getElem?_eq_some_iff.1 a).1⟩ (by simp [w₁])).elim,
    fun j u => by simp [lvl] at u, by simp [w₁], rfl, rfl, by simp [w₁, seats_length], by simp [tr₂, seats_length]⟩, ⟨fun _ => id, fun _ _ => ⟨rfl, rfl⟩⟩,
    fun j => ⟨fun x hx => Option.some.inj ((at_seat _ l j).symm.trans hx) ▸ (st₂ j).1, fun _ => [], nofun, (n₂.2 _).trans (n₁ _)⟩⟩
  obtain ⟨made, talk, -⟩ := talked_of (S := A) (cl := fun j => w₁.links.length + j) (word := fun _ => []) okA
    ⟨F₁.kind, P₁.fit.nonce, fun a i j ne => ((fr i).2.2.2.2.2.2.2.2.2.2.2 a).2 j ne.symm⟩ (spread_key (S := S₁) t₁ N₁ F₁) (fun _ a => absurd (by rw [show A.t = _ from t₁]; rfl) a)
    (fun j => (st₂ j).2.imp fun _ v => ⟨n₃.1 v.1, v.2⟩) fun j => (hd₃ j).2
  have n28 : passAt A.t + A.N = 28 := by rw [show passAt A.t = 23 from pa₁, show A.N = 5 from N₁]
  rw [n28] at q₃ g₃ y₃ talk
  have late (j) : A.Passed (L.core m₃) j ∧ (j, S₁.key, S₁.v j) ∈ (L.core m₃).2.stored := by
    have := (q₃ j).1
    revert this; rcases A₃ j with c | c <;> intro this
    · exact absurd this.1 (by rw [show passAt A.t = 23 from pa₁]; exact show ¬ 28 < 23 by decide)
    · have a : lvl 28 ∅ j - passAt A.t = 5 := by rw [show passAt A.t = 23 from pa₁]; rfl
      exact ⟨this.2.1, this.2.2.2.1 4 (by omega) s₁⟩
  let parts := batchTask y nm' (MoulinMajority.Approvals.keyOf S₁.g h S₁.key.rho S₁.key.t)
  have nl : nm'.length = 64 := hashOf_length ..
  have few : ∀ p ∈ parts, p.length ≤ 64 := by simp only [parts, batchTask, List.forall_mem_cons, ly, nl, MoulinMajority.Approvals.keyOf, hashOf_length]; decide
  have db : MoulinMajority.decodeParts (MoulinMajority.encode parts) = some parts := decode_short (by simp [parts, batchTask]) few
  have nk : ¬ Keying (MoulinMajority.encode parts) := by
    rw [Keying, part, db]; exact show ¬ (([2] : Bytes) = [1] ∨ ([2] : Bytes) = [3]) by decide
  have tasks : ∀ a ∈ (L.core m₃).1.runs, a.transcript.task = .keygen 0 := fun a m => (b₃.tasks a m).elim id (·.trans t₁)
  obtain ⟨d₄, l', m₄, y₄, r₄, c₄, tr₄, fr', n₄, st₄⟩ := start_all F Lg (t := S₂.t) (parts := parts) (z := (L.core m₃).1) (s := (L.core m₃).2) (w := w₃) (Q := fun _ _ => True)
    (fun j n _ => ⟨⟨by simp [show Tri.corrupt = ∅ from rfl], short (by simp [parts, batchTask]) fun p u => (few p u).trans (by decide), fun a => absurd a nk, fun a => absurd (.inl a.1) nk⟩, trivial⟩)
    r₃ rfl trivial (fun j => ⟨g₃.wire.1 ▸ ky, g₃.wire.1 ▸ g₃.wire.2.1, .inr (by
      obtain ⟨x, m, e⟩ := g₃.full j fun _ => show 27 ≤ 28 by decide
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Sit × Bytes × MoulinMajority.KeyInfo × (Sit → ℕ) => decide (x.1 = j))).2 ⟨x, m, decide_eq_true e⟩)
      have hx' := List.find?_some hx
      obtain ⟨a, b⟩ := g₃.recs x (List.mem_of_find?_eq_some hx)
      exact ⟨nm', S₁.key, x.2.2.2, nl, home, by rw [hx, ← of_decide_eq_true hx', ← a, ← show _ = S₁.key from b], g₃.recs, by rw [g₃.wire.1], t₂⟩)⟩)
    (fun e => by rw [t₂] at e; cases e) b₃.len.le (fun a m => by rw [tasks a m]; rfl) db F₂.kind.ok F₂.kind.old (fun j => by rw [t₂, share_of (key := S₁.key) b₃.recs.1 (late j).2]; rfl)
    (fun a m => by rw [tasks a m, t₂]; simp [MoulinMajority.Task.cap, tb]) (by rw [t₂]; exact Nat.one_pos) y₃
  let ν' (j : Sit) := (l' j).nonce
  have mate (i : Sit) : ∃ x, (w₃.links ++ Ideal.seats.map l').find? (fun x => decide (x.party = i ∧ ν' i = x.nonce)) = some x :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨l' i, List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i)), decide_eq_true ⟨(fr' i).1, rfl⟩⟩)
  choose mt hm using mate
  have ρ₂ : Run.ridOf ν' h parts = List.ofFn (Ideal.mark sid 100) := congrArg (fun c => List.ofFn (Ideal.mark sid c)) (code_batch_rid _)
  let R₂ (n : ℕ) := Run.heard S₂.t (Run.at' S₂.t n) (S₂.B n) ν' (Run.ridOf ν' h parts) (if n = 0 then some fun i => (mt i).first else none)
  let B := S₂.on p₂ R₂ [(A.I, 0)] 6
  have pa₂ : passAt S₂.t = 17 := by rw [t₂]; rfl
  have recs₂ {s : MoulinMajority.State Tri} (a : ∀ y ∈ s.stored, y.2.1 = S₁.key ∧ y.2.2 = S₁.v y.1) (b : ∀ j, (j, S₁.key, S₁.v j) ∈ s.stored) : B.Recs s :=
    ⟨show ∀ y ∈ s.stored, y.2.1 = S₂.key ∧ y.2.2 = S₂.v y.1 from k₂ ▸ v₂ ▸ a, fun _ => show ∀ j, (j, S₂.key, S₂.v j) ∈ s.stored from k₂ ▸ v₂ ▸ b⟩
  have okB : B.Ok := ok₂ R₂ [(A.I, 0)] 6 (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) (List.lookup_eq_none_iff.2 fun x m => by
      obtain rfl := List.mem_singleton.1 m
      simpa using fun e : B.I = A.I => by have : S₂.t = S₁.t := congrArg (·.1) e; rw [t₁, t₂] at this; cases this) fun j s of rc _ => by
    rw [Sign.enter_batch t₂]
    have : ((⟨S₂.t, B.past (passAt S₂.t)⟩ : MoulinMajority.Transcript Tri).reply 4).word = 0 :=
      congrArg (·.word) (B.past_reply (passAt S₂.t) 3 (by omega))
    have sh : s.share (tb S₁.key) j = some (S₁.v j) := share_of (v := S₁.v) (k₂ ▸ v₂ ▸ rc.1) (k₂ ▸ v₂ ▸ rc.2 s₂ j)
    rw [this, sh, Option.getD_some, ← own₂, κ₂]; rfl
  have n19 : passAt B.t + B.N = 19 := by rw [show passAt B.t = 17 from pa₂, show B.N = 2 from N₂]
  have p4 : part (MoulinMajority.encode parts) 1 ≠ [4] := by rw [part, db]; exact show ([2] : Bytes) ≠ [4] by decide
  have P₂ : Passes (S := B) (tablesOf tab) Ready Signs L ν' parts (fun i => (mt i).first) (fun j => w₃.links.length + j) 100 false nm' :=
    ⟨F, Lg, ⟨okB, .inr ⟨_, home, t₂⟩, fun j => (fr' j).2.2.2.2.2.2.2.2.2.2.1, fun i j e => by simpa [Fin.ext_iff] using e, fun _ => rfl,
      fun l r p m e y z a b _ d mk u => M.batch l r p m e y z a ⟨_, home, b.trans t₂⟩ (d.trans ρ₂) mk (by
        rw [show B.wd = 0 from wd₂, Pi.zero_apply, ite_self] at u; exact u), M.next⟩,
      fun z => by rw [sessionInput, db]; exact congrArg (Ideal.mark sid) (code_batch_rid _), fun n => by rw [show B.sto = none from s₂]; simp,
      fun a => absurd a nk, p4, nofun⟩
  have l3 := g₃.wire.2.2.1; have e3 := g₃.wire.2.2.2
  have H := at_all (d₀ := d₄) (ct := fun _ _ => []) (pk := pk) (ro := w₁.committees) (len := 6) (base := 91) P₂ ⟨d₄, _, m₄, y₄, r₄,
    mid_start (S := B) okB c₄ fr' (fun i => ⟨_, hm i, rfl, fun e => by rw [show B.t = _ from t₂] at e; cases e⟩) b₃.tables (late ⟨0, by decide⟩).1.1
      (by rw [b₃.len]; rfl) tasks (recs₂ b₃.recs.1 fun j => (late j).2) b₃.met,
    ⟨fun j => ⟨_, by rw [tr₄, l3, ← e3]; exact at_seat _ _ j, fresh⟩, fun i e a b => by
      have lt := (List.getElem?_eq_some_iff.1 a).1
      rw [tr₄, List.length_append, List.length_map, seats_length] at lt
      have i3 : i < 3 := by_contra fun c => b ⟨i - 3, by show _ < 3; omega⟩ (by simp only [l3]; omega)
      obtain ⟨e', a', T⟩ := g₃.ents ⟨i, i3⟩
      rw [tr₄, List.getElem?_append_left (by omega)] at a
      cases a.symm.trans ((congrArg (d₃.t.2[·]?) (Nat.zero_add i).symm).trans a')
      exact fun v => absurd (mark_inj (List.ofFn_injective (T.id _ v))) (by decide),
    fun j _ => g₃.full j fun _ => show 27 ≤ 28 by decide, fun x m => (g₃.recs x m).imp_right (·.trans k₂.symm), g₃.wire.1, g₃.wire.2.1,
    by simp [l3, seats_length], by simp [tr₄, e3, seats_length]⟩, ⟨fun _ => id, fun _ _ => ⟨rfl, rfl⟩⟩,
    fun j => ⟨fun x hx => Option.some.inj ((at_seat _ l' j).symm.trans hx) ▸ (st₄ j).1, fun _ => [], nofun,
      (n₄.2 _).trans ((n₃.2 _ fun i => by have : i.val < 3 := i.2; simp only [w₁, l3, List.length_nil]; omega).1.trans ((n₂.2 _).trans (n₁ _)))⟩⟩
  rw [n19] at H
  exact ⟨sid, tab, B, g₁, L, _, _, _, _, p, ν', parts, _, _, nm', pk, _, d₄, _, made, M, t₂.trans (congrArg tb k₁), N₂, k₂.trans k₁, fin₂, s₂, rfl,
    fun j => ⟨by rw [show B.own j = _ from own₂ j, update_self, hKy], (congrFun v₂ j).trans (hKy j)⟩, k₁ ▸ tied, ⟨nk, p4⟩,
    ⟨fun j => ⟨n₄.1 (talk j).1, (n₄.2 _).trans ((congrArg d₃.log.repliesTo (Nat.zero_add j.val).symm).trans (t₁ ▸ (talk j).2))⟩, fun j => by
      obtain ⟨e, a, T⟩ := g₃.ents j
      exact ⟨e, by rw [tr₄, Option.mem_def, List.getElem?_append_left (by rw [e3]; exact j.2)]; exact (congrArg (d₃.t.2[·]?) (Nat.zero_add j.val).symm).trans a, T.party, T.task⟩,
      fun j => l3 ▸ Nat.le_add_right ..⟩,
    ⟨okB, ⟨F₂.kind, P₂.fit.nonce, fun a => by rw [show B.t = _ from t₂] at a; cases a⟩, spread_batch (S := S₂) (told := fun _ => κ.revealed) t₂ N₂ F₂,
      fun j => (st₄ j).2.imp fun _ v => ⟨v.1, v.2.plain F₂.kind (by rw [show B.t = _ from t₂]; exact Nat.succ_ne_zero 3)⟩⟩, H⟩
end Refine.Moulin.Honest
