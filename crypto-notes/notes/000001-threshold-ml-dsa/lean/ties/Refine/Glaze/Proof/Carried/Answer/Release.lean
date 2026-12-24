import Refine.Glaze.Proof.Carried.Answer.Reply
/-! # The checks of Answer in the text -/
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
namespace Answer
variable {Y : Setup} {α : Type} {g : Y.Tables} {φ : Form} {X : Outer} {dl : Public × Ledger Y.G × Vault Y.G} {i : Party Y.ρ}
  {S : Finset (Party Y.ρ)} {f : Flow}

theorem own_H {l : String} (h : l ≠ "glaze/commit") : (programsFor X dl i S f).H l = X.H l := by
  funext y n; simp [programsFor, h]
def twistAt (g : Y.Tables) (seed : Dig) (j : Party Y.ρ) (n : ℕ) : Twist .spec := g (.inl (.inr (.inl (.inr (.tossOut seed j n)))))
/-- The game takes the reply raw of member j. -/
def Takes (g : Y.Tables) (φ : Form) (id : B32) (B : ℕ) (root seed : Dig) (lam : Glaze.Game.Four) (n : ℕ) (c : Chal) (j : Party Y.ρ)
    (v : Dig × Fin Y.ρ.K × Score) (x : Heard Y) : Prop :=
  x.1.1 = v ∧ Checks g x.2 (id, j, root) B (FullClaim.shown (Γ := Y.G) ⟨n, v.1, c, twistAt g seed j n, lam, v.2.2, x.1.2⟩)

theorem check_of {O : Outside} {Γ : Setting} {p : Pool} {t b k ct l o raw r s a} {c : Pick} (hv : 72 ≤ raw.length ∧ raw.take 72 = Pool.view (Pool.head O Γ ct c) k o)
    (hr : (Pool.readProved Γ (Glaze.depth (p.blocks + p.blocks * Γ.perBlock))).all raw = .ok r)
    (hs : p.statement O Γ t p.set[l]! b k c.c ct o r.links r.block r.values = some s) (ha : O.verify s r.proof = some a) :
    (p.checkReply O Γ t b k ct c l o raw).run = some (if
      Leads O.H p.roots[l]! (O.leafDigest (context p.id p.set[l]! b) k r.values r.salt) (p.blocks + b * Γ.perBlock + k) r.path ∧
      Leads O.H p.roots[l]! r.block b r.blockPath ∧ a then .ok r.links else .error (.party p.set[l]!)) := by
  have ok {α β} (x : α) (k : α → Run β) : ((liftM (Except.ok x : Except Abort α) : Run α) >>= k).run = (k x).run := rfl
  have so {α β} (x : α) (k : α → Run β) : ((liftM (some x : Option α) : Run α) >>= k).run = (k x).run := rfl
  have er {α β} (e) (k : α → Run β) : ((liftM (Except.error e : Except Abort α) : Run α) >>= k).run = some (.error e) := rfl
  simp only [Pool.checkReply, need, if_pos hv, hr, Except.toOption, orElse, Option.elim_some, ok]
  by_cases c1 : Leads O.H p.roots[l]! (O.leafDigest (context p.id p.set[l]! b) k r.values r.salt) (p.blocks + b * Γ.perBlock + k) r.path
  swap; · simp only [c1, if_false, er, false_and]
  by_cases c2 : Leads O.H p.roots[l]! r.block b r.blockPath
  swap; · simp only [c1, c2, if_true, if_false, er, ok, false_and, and_false]
  simp only [c1, c2, if_true, ok, hs, so, ha, true_and]
  cases a
  · simp only [Bool.false_eq_true, if_false, er]
  · simp only [if_true, ok]; rfl

theorem reply_run (hX : ReadsAll X g φ 0) {p : Pool} {t : Toss} {id : B32} {B b l : ℕ} {root seed : Dig} {lam c} {j : Party Y.ρ}
    {v : Dig × Fin Y.ρ.K × Score} (hid : p.id = str id) (hB : p.blocks = B) (hb : b < B) (big : B * Y.ρ.K < 2 ^ 16) (hl : p.set[l]! = j.val)
    (hr : p.roots[l]! = str root) (hs : t.seed = str seed) (hlam : t.lambda = four lam) {pick : Pick} (hc : pick.c = chal c)
    (raw : Bytes) :
    let run := (p.checkReply (programsFor X dl i S f) (Y.numbers X dl.1) t b v.2.1 (str v.1) pick l (field v.2.2) raw).run
    let T := Takes g φ id B root seed lam (b * Y.ρ.K + v.2.1) c j v
    (∃ x ∈ heard φ B raw, T x ∧ run = some (.ok (four x.1.2))) ∨ (¬ ∃ x ∈ heard φ B raw, T x) ∧ ∃ e, run = some (.error e) := by
  intro run T
  have hd : Pool.head (programsFor X dl i S f) (Y.numbers X dl.1) (str v.1) pick = str v.1 := if_pos rfl
  have kK := v.2.1.isLt
  have lt : b * Y.ρ.K + v.2.1 < B * Y.ρ.K := calc
    b * Y.ρ.K + v.2.1 < (b + 1) * Y.ρ.K := by rw [Nat.add_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_right _ hb
  have KB : Y.ρ.K ≤ B * Y.ρ.K := Nat.le_mul_of_pos_left _ (by omega)
  have bB : B ≤ B * Y.ρ.K := Nat.le_mul_of_pos_right _ (by omega)
  have div : (b * Y.ρ.K + v.2.1) / Y.ρ.K = b := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt kK, Nat.zero_add]
  have md : (b * Y.ρ.K + v.2.1) % Y.ρ.K = v.2.1 := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt kK]
  have hT (l r) : str (argued g (.tree l r)) = node (programsFor X dl i S f).H (str l) (str r) := by
    rw [node, own_H (by decide)]; exact hX.gives (.inl (.inr (.inr (.tree l r))))
  obtain ⟨sh, rot, e1, -, e2⟩ := hX.gives (.inl (.inr (.inl (.inr (.tossOut seed j (b * Y.ρ.K + v.2.1)))))) (by omega)
  have st (links block values) : p.statement (programsFor X dl i S f) (Y.numbers X dl.1) t j b v.2.1 (chal c) (str v.1) (field v.2.2)
      (four links) block values = some (statement (Y.numbers X dl.1) (G := Y.G) (id, j, root)
        ⟨b * Y.ρ.K + v.2.1, v.1, c, twistAt g seed j (b * Y.ρ.K + v.2.1), lam, v.2.2, links⟩ block values) := by
    have s' : shifts (programsFor X dl i S f).H = shifts X.H := by funext a b c; rw [shifts, shifts, stream, own_H (by decide)]; rfl
    have : (programsFor X dl i S f).expand (str seed) j (b * Y.ρ.K + v.2.1) = some rot := e1
    simp only [Pool.statement, hs, show (Y.numbers X dl.1).perBlock = Y.ρ.K from rfl, this, s', ← sh, hlam, hid, statement, div,
      Late.chal_list, Option.bind_eq_bind, Option.bind_some]
    rw [show (programsFor X dl i S f).rounded rot = some _ from congrArg some e2]
    rfl
  have dep : Glaze.depth (p.blocks + p.blocks * (Y.numbers X dl.1).perBlock) = Glaze.Game.depth Y.G B := by rw [hB]; rfl
  have shape (x : Heard Y) (π) (h1 : x.2.path.length = Glaze.Game.depth Y.G B) (h2 : x.2.blockPath.length = Glaze.Game.depth Y.G B)
      (h3 : π.length < 2 ^ 32) (h5 : raw = viewBytes x.1 ++ openingBytes x.2 π) (h4 : ∀ q ∈ φ.dec π, q = x.2.proof) :
      (T x ∧ run = some (.ok (four x.1.2)) ∨ ∃ e, run = some (.error e)) ∧ (φ.dec π = none → ∃ e, run = some (.error e)) ∧
        (φ.dec π ≠ none → T x → run = some (.ok (four x.1.2))) := by
    obtain ⟨r1, r2⟩ := read_of (Γ := Y.numbers X dl.1) rfl x h1 h2 h3
    rw [← h5] at r1 r2
    by_cases c0 : x.1.1 = v
    swap
    · have : run = some (.error .nobody) := by
        simp only [run, Pool.checkReply, hd, r2]
        rw [need, if_neg fun e => c0 (let ⟨a, b, c⟩ := view_inj (by omega) (by omega) e.2; Prod.ext a (Prod.ext (Fin.ext b) c))]; rfl
      exact ⟨.inr ⟨_, this⟩, fun _ => ⟨_, this⟩, fun _ h => (c0 h.1).elim⟩
    rw [c0] at r2
    have len : 72 ≤ raw.length := by
      have := congrArg List.length r2
      rw [List.length_take, Honest.view_length (by simp)] at this; omega
    have ld : (programsFor X dl i S f).leafDigest (context (str id) j b) v.2.1 (leafList x.2.leaf) (str x.2.salt) = _ :=
      hX.gives (.inl (.inr (.inr (.entries (id, j, b) v.2.1 x.2.leaf x.2.salt)))) (by show b < _; omega) (by omega)
    have vf := hX.verifies X.H dl.1 (id, j, root) ⟨b * Y.ρ.K + v.2.1, v.1, c, twistAt g seed j (b * Y.ρ.K + v.2.1), lam, v.2.2, x.1.2⟩
      x.2.block x.2.leaf π (by show (_ : ℕ) / _ < _; rw [div]; omega)
    have ci := checks_iff g hT x.2 (id, j, root) (FullClaim.shown (Γ := Y.G)
      ⟨b * Y.ρ.K + v.2.1, v.1, c, twistAt g seed j (b * Y.ρ.K + v.2.1), lam, v.2.2, x.1.2⟩) h1 h2
    have ck := check_of (O := programsFor X dl i S f) (l := l) (r := readAs x π) (c := pick) ⟨len, hd.symm ▸ r2⟩ (dep ▸ r1)
      (by rw [hc, hl]; exact st x.1.2 _ _) vf
    simp only [FullClaim.shown, div, md, lt, true_and] at ci
    rw [div, md] at ci
    simp only [readAs, hr, hl, hid, hB, ld, FullClaim.shown, div, show (Y.numbers X dl.1).perBlock = Y.ρ.K from rfl, Nat.add_assoc,
      decide_eq_true_eq] at ck
    have tx : T x ↔ _ := (and_iff_right c0).trans ci
    rcases ed : φ.dec π with _ | q
    · simp only [ed, Option.not_mem_none, false_and, exists_false, and_false, if_false] at ck
      exact ⟨.inr ⟨_, ck⟩, fun _ => ⟨_, ck⟩, fun h => (h rfl).elim⟩
    obtain rfl := h4 q ed
    simp only [ed, Option.mem_def, Option.some.injEq, exists_eq_left'] at ck
    by_cases c1 : T x
    · have := ck.trans (congrArg some (if_pos (tx.1 c1)))
      exact ⟨.inl ⟨c1, this⟩, nofun, fun _ _ => this⟩
    · exact ⟨.inr ⟨_, ck.trans (congrArg some (if_neg fun h => c1 (tx.2 h)))⟩, nofun, fun _ h => (c1 h).elim⟩
  unfold heard anyOf
  split
  · rename_i h
    obtain ⟨h1, h2, π, h3, h4, h5⟩ := h.choose_spec
    obtain ⟨a, -, b⟩ := shape _ π h1 h2 h3 h5 fun q e => Option.some.inj (e.symm.trans h4)
    by_cases c1 : T h.choose
    · exact .inl ⟨_, rfl, c1, b (by rw [h4]; nofun) c1⟩
    · exact .inr ⟨fun ⟨x, e, y⟩ => c1 (Option.some.inj e ▸ y), a.resolve_left fun z => c1 z.1⟩
  rename_i h
  refine .inr ⟨by simp, ?_⟩
  by_cases c0 : 72 ≤ raw.length ∧ raw.take 72 = Pool.view (str v.1) v.2.1 (field v.2.2)
  swap; · exact ⟨.nobody, by simp only [run, Pool.checkReply, hd]; rw [need, if_neg c0]; rfl⟩
  rcases er : (Pool.readProved (Y.numbers X dl.1) (Glaze.Game.depth Y.G B)).all raw with e | r
  · exact ⟨_, by simp only [run, Pool.checkReply, hd, dep, er]; rw [need, if_pos c0]; rfl⟩
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := of_read rfl er v c0.2 ((φ.dec r.proof).getD ⟨0, 0, 0, 0, 0, 0, fun _ => none⟩)
  rcases ed : φ.dec r.proof with _ | q
  · exact (shape x _ h1 h2 h4 h5 (by simp [ed])).2.1 ed
  · exact (h ⟨x, h1, h2, _, h4, by rw [h3, ed]; rfl, h5⟩).elim

theorem fold_run (place : ℕ) (x : ℕ → Run Four) (A : ℕ → Prop) (a : ℕ → Four) (init : Four) : ∀ n,
    (∀ l < n, l ≠ place → A l ∧ (x l).run = some (.ok (a l)) ∨ ¬ A l ∧ ∃ e, (x l).run = some (.error e)) →
    let run := ((List.range n).foldlM (fun sum l => if l = place then pure sum else (sum + ·) <$> x l) init : Run Four).run
    (∀ l < n, l ≠ place → A l) ∧ run = some (.ok (init + ∑ l ∈ Finset.range n, if l = place then 0 else a l)) ∨
      (¬ ∀ l < n, l ≠ place → A l) ∧ ∃ e, run = some (.error e)
  | 0, _ => .inl ⟨nofun, by simp⟩
  | n + 1, h => by
    intro run
    have e : run = ExceptT.run (((List.range n).foldlM (fun sum l => if l = place then pure sum else (sum + ·) <$> x l) init : Run Four) >>=
        fun sum => if n = place then pure sum else (sum + ·) <$> x n) := by simp [run, List.range_succ]
    rw [ExceptT.run_bind] at e
    rcases fold_run place x A a init n fun l hl => h l (by omega) with ⟨h1, h2⟩ | ⟨h1, z, h2⟩
    swap; · exact .inr ⟨fun c => h1 fun l hl => c l (by omega), z, by rw [e, h2]; rfl⟩
    rw [h2] at e
    by_cases c : n = place
    · refine .inl ⟨fun l hl hp => h1 l (by omega) hp, ?_⟩
      rw [e, Finset.sum_range_succ, if_pos c, add_zero]; simp only [if_pos c]; rfl
    simp only [if_neg c] at e
    rcases h n (by omega) c with ⟨h3, h4⟩ | ⟨h3, z, h4⟩
    · refine .inl ⟨fun l hl hp => (Nat.lt_succ_iff_lt_or_eq.1 hl).elim (h1 l · hp) (· ▸ h3), ?_⟩
      rw [e, Finset.sum_range_succ, if_neg c, ← add_assoc]
      show ExceptT.run (_ <$> x n) = _
      rw [ExceptT.run_map, h4]; rfl
    · refine .inr ⟨fun d => h3 (d n (by omega) c), z, ?_⟩
      rw [e]
      show ExceptT.run (_ <$> x n) = _
      rw [ExceptT.run_map, h4]; rfl
theorem replies_app (place : ℕ) (x : ℕ → Bytes) (hx : ∀ l, (x l).length < 2 ^ 32) : ∀ (n : ℕ) (t : Bytes),
    ((List.range n).mapM fun l => if l = place then pure [] else Parse.string : Parse (List Bytes))
      (((List.range n).map fun l => if l = place then [] else le 4 (x l).length ++ x l).flatten ++ t) =
      some ((List.range n).map fun l => if l = place then [] else x l, t)
  | 0, _ => rfl
  | n + 1, t => by
    rw [List.range_succ, List.mapM_append, List.map_append, List.map_append, List.flatten_append, List.append_assoc]
    simp only [List.mapM_cons, List.mapM_nil, Parse.bind_some, Parse.pure_some]
    refine ⟨_, _, replies_app place x hx n _, _, _, ⟨if n = place then [] else x n, t, ?_, _, _, ⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl⟩
    split
    · simp [Parse.pure_some, *]
    · simpa [*] using Honest.string_app (s := t) (hx n)
theorem replies_short (place : ℕ) : ∀ (L : List ℕ) {m t : Bytes} {rs : List Bytes},
    (L.mapM fun l => if l = place then pure [] else Parse.string : Parse (List Bytes)) m = some (rs, t) → ∀ x ∈ rs, x.length < 2 ^ 32
  | [], _, _, _, h => by obtain ⟨rfl, -⟩ := Parse.pure_some.1 h; simp
  | l :: L, _, _, _, h => by
    simp only [List.mapM_cons, Parse.bind_some, Parse.pure_some] at h
    obtain ⟨x, _, h1, xs, _, h2, rfl, rfl⟩ := h
    intro y hy
    rcases List.mem_cons.1 hy with rfl | hy
    · split at h1
      · rw [← (Parse.pure_some.1 h1).1]; simp
      · obtain ⟨n, _, b1, b2⟩ := Parse.bind_some.1 h1
        rw [(Parse.take_le b2).1]; exact Parse.num_lt b1
    · exact replies_short place L h2 y hy
end Answer

end Refine.Glaze.Play
