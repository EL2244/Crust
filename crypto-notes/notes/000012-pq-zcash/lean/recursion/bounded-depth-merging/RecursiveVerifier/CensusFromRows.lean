import RecursiveVerifier.CounterCensus
import RecursiveVerifier.TextCalls
import LedgerRules.RowsToNodeStep
/-! ROWS => no call that the rows read has the marker, a check role and a rank other than a child's. -/
namespace RecursiveVerifier.CounterCensus
open CompiledCircuits TowerField List
open RowChecker (blk)
open Leaf (Calls BK d4)
variable {Lg : Calls} {w : ℕ → K} {has : Rq → Bool} {own : Kv} {kids : List Kv} {b : ByteArray} {cap : ℕ} {A : Adv} (one : w 168 = 1#64)
theorem ev_sum : ∀ l : List Kv, (∀ f ∈ l, (ev w f).msb = false) → (ev w (l.foldr add [])).msb = false
  | [], _ => by simp
  | f :: l, h => by rw [foldr_cons, ev_add, BitVec.msb_xor, h f (.head _), ev_sum l fun g m => h g (.tail _ m)]; rfl
def Inv (w : ℕ → K) (S : Array Bool) : Prop := ∀ j, S.getD j false → (ev w (vr j)).msb = false
theorem fields {k r : ℕ} (h : r < 256) : (k ^^^ 2 ^ 55 * r) / 2 ^ 44 % 8 = k / 2 ^ 44 % 8 ∧ (k / 2 ^ 55 = 256 → (k ^^^ 2 ^ 55 * r) / 2 ^ 55 = 256 + r) := by
  refine ⟨?_, fun e => by rw [Nat.xor_div_two_pow, e, Nat.mul_div_cancel_left _ (by decide), (NodeText.rk55 r h).2]⟩
  rw [Nat.xor_div_two_pow, show 8 = 2 ^ 3 from rfl, Nat.xor_mod_two_pow, show 2 ^ 55 * r / 2 ^ 44 % 2 ^ 3 = 0 by omega, Nat.xor_zero]
section
variable (hs : ∀ q, has q → Holds w q)
include one hs
theorem ok_low {S e} (i : Inv w S) (h : Ce.ok has S e) : (ev w (vr e.j)).msb = false := by
  simp only [Ce.ok, Bool.and_eq_true, all_eq_true, Bool.not_eq_true'] at h
  rw [(holds_eq ..).1 (hs _ h.2)]
  refine ev_sum _ (forall_mem_append.2 ⟨forall_mem_cons.2 ⟨ev_ck one _ ▸ h.1.1.1, forall_mem_map.2 fun j m => i j (h.1.1.2 j m)⟩, forall_mem_flatMap.2 fun x m => forall_mem_map.2 fun y n => ?_⟩)
  have u := h.1.2 x m
  have v := (symb_sound (Lg := fun _ _ _ _ _ _ _ => False) (c := realC) nofun (fun _ _ => []) one (cap := 0) nofun 0 x.1.1 (y := []) ⟨rfl, nofun⟩ u.1.1 fun q z => hs q (u.1.2 q z)).get y.1
  rw [ev_scl, show ev w ((bop x.1).val.getD y.1 ([], false)).1 = _ from v.1]
  rcases v.2 (u.2 y n).1 with z | z <;> rw [z]; simp; simpa using (u.2 y n).2
theorem low_inv : ∀ l S, Inv w S → Inv w (low has S l)
  | [], _, i => i
  | e :: l, S, i => low_inv l _ <| by
    dsimp only; split; swap; exact i
    intro j m; by_cases c : e.j = j; exact c ▸ ok_low one hs i ‹_›
    exact i j (by simpa [Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne c] using m)
theorem tag_v {j k rk} (h : tag has j k rk) (l : (ev w rk).toNat < 256) : (w (256 * j + 166)).toNat = k.toNat ^^^ 2 ^ 55 * (ev w rk).toNat := by
  have := (holds_eq ..).1 (hs _ h)
  rw [ct, ev_vr, ev_add, ev_ck one, ev_scl, ← BitVec.setWidth_eq (ev w rk), ← BitVec.ofNat_toNat, (NodeText.rk55 _ l).1] at this
  rw [this, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
end
/-- bit 63 clear, or role 6 or 7, or the rank of a child -/
def Cls (w : ℕ → K) (kids : List Kv) (t : K) : Prop := t.toNat < 2 ^ 63 ∨ 6 ≤ t.toNat / 2 ^ 44 % 8 ∨ ∃ c ∈ kids, t.toNat / 2 ^ 55 = 256 + (ev w c).toNat
theorem Cls.not_sl {t l r} (h : Cls w kids t) (k : ∀ c ∈ kids, (ev w c).toNat < r) : ¬ Tag.Sl r (NodeText.ctD t l) := fun s => by
  have a : t.toNat / 2 ^ 55 = 256 + r := s.2.1; have b : t.toNat / 2 ^ 44 % 8 < 6 := s.2.2.2
  rcases h with h | h | ⟨c, m, h⟩; omega; omega; have := k c m; omega
/-- w with the unread blocks switched off -/
def Adv.sw (A : Adv) (w : ℕ → K) (c : ℕ) : K := if off A c then 0 else w c
theorem w_eq {c} (h : c % 256 ≠ 167) : A.sw w c = w c := if_neg (by simp [off, h])
theorem lcv_eq : ∀ l : Lc, l.all (!off A ·.1) → lcv (A.sw w) l = lcv w l
  | [], _ => rfl
  | e :: l, h => by rw [all_cons, Bool.and_eq_true] at h; rw [lcv, lcv, lcv_eq l h.2, Adv.sw, if_neg (by simpa using h.1)]
theorem dotv_eq : ∀ l : List (Lc × Lc), (∀ p ∈ l, p.1.all (!off A ·.1) ∧ p.2.all (!off A ·.1)) → dotv (A.sw w) l = dotv w l
  | [], _ => rfl
  | p :: l, h => by rw [dotv, dotv, lcv_eq _ (h p (.head _)).1, lcv_eq _ (h p (.head _)).2, dotv_eq l fun q m => h q (.tail _ m)]
theorem bk_off {j} (h : BK Lg (blk w j)) : BK Lg (blk (A.sw w) j) := by
  have e : ∀ i < 256, i ≠ 167 → blk (A.sw w) j i = blk w j i := fun i l n => w_eq (by omega)
  have s : ∀ i, (blk (A.sw w) j 167).getLsbD i → blk (A.sw w) j 167 = blk w j 167 := fun i => by unfold blk Adv.sw; split <;> simp
  refine ⟨fun x => ?_, fun u l x => ?_, ?_⟩
  · have := h.1 (s _ x ▸ x); simpa (disch := decide) only [d4, e, s _ x] using this
  · rw [e _ (by omega) (by omega), e _ (by unfold Block.inW; split <;> omega) (by unfold Block.inW; split <;> omega)]; exact h.2.1 u l (s _ x ▸ x)
  · unfold Block.AluRel Block.cin; rw [e 188 (by decide) (by decide), e 189 (by decide) (by decide), e 190 (by decide) (by decide), e 191 (by decide) (by decide), e 192 (by decide) (by decide)]; exact h.2.2
variable (k : cen own kids b cap A) (sat : (glueC b).Sat w)
include k sat
theorem sat_off : (glueC b).Sat (A.sw w) := by
  have h := all_eq_true.1 (Bool.and_eq_true_iff.1 k).1
  simp only [lcs, forall_mem_append, forall_mem_flatMap, forall_mem_cons, not_mem_nil, false_imp_iff, implies_true, and_true] at h
  exact ⟨fun r m => by rw [lcv_eq _ (h.1.1 r m).1, lcv_eq _ (h.1.1 r m).2.1, lcv_eq _ (h.1.1 r m).2.2]; exact sat.1 r m, fun r m => (lcv_eq _ (h.1.2 r m)).trans (sat.2.1 r m),
    fun r m => by rw [lcv_eq _ (h.2 r m).1, dotv_eq _ (h.2 r m).2]; exact sat.2.2 r m⟩
include one
theorem cen_cls (l : ∀ c ∈ own :: kids, (ev w c).toNat < 256) : ∀ j < cap, A.idle j ∨ Cls w kids (w (256 * j + 166)) := fun j u => by
  have h := all_eq_true.1 (Bool.and_eq_true_iff.1 k).2 j (mem_range.2 u)
  have hs : ∀ q, decide ((tableC b)[(index (tableC b)).find (toRow q)]? = some (toRow q)) → Holds w q := fun q e => (holds_toRow q).1 (tableC_holds sat _ (Array.mem_of_getElem? (of_decide_eq_true e)))
  simp only [Bool.or_eq_true, Bool.and_eq_true, any_eq_true, decide_eq_true_eq] at h
  obtain ((h | h) | ⟨a, c, m, h⟩) | ⟨a, c, m, h⟩ := h
  · exact .inl h
  · have := low_inv one hs _ _ (fun j m => by simp [Array.getD_eq_getD_getElem?, Array.getElem?_replicate] at m; split at m <;> cases m) _ h
    rw [ev_vr, BitVec.msb_eq_false_iff_two_mul_lt] at this; exact .inr (.inl (by omega))
  · have z : (ev w c).toNat < 256 := (mem_cons.1 m).elim (fun e => e ▸ (by decide : (0#64).toNat < 256)) fun e => mem_singleton.1 e ▸ l _ (.head _)
    exact .inr (.inr (.inl (by rw [tag_v one hs h z, (fields z).1]; exact a)))
  · have z := l c (.tail _ m); exact .inr (.inr (.inr ⟨c, m, by rw [tag_v one hs h z, (fields z).2 a]⟩))
/-- THE CENSUS. A.sw w meets the same rows and has the same words but for unread control words; if the children's ranks are below the own rank, no block that is on makes a call in X_r for r >= the own rank. -/
theorem census (bk : ∀ j < cap, BK Lg (blk w j)) : let u := A.sw w; (u 168 = 1#64 ∧ (∀ j < cap, BK Lg (blk u j)) ∧ (glueC b).Sat u ∧ ∀ c, c % 256 ≠ 167 → u c = w c) ∧
    ((ev u own).toNat < 256 → (∀ c ∈ kids, (ev u c).toNat < (ev u own).toNat) → ∀ j < cap, (blk u j 167).getLsbD 56 → Cls u kids (blk u j 166) ∧ ∀ r l, (ev u own).toNat ≤ r → ¬ Tag.Sl r (NodeText.ctD (blk u j 166) l)) := by
  have o : A.sw w 168 = 1#64 := (w_eq (by decide)).trans one
  refine ⟨⟨o, fun j l => bk_off (bk j l), sat_off k sat, fun _ => w_eq⟩, fun p q j l x => ?_⟩
  have := (cen_cls o k (sat_off k sat) (forall_mem_cons.2 ⟨p, fun c m => (q c m).trans p⟩) j l).resolve_left fun i => by
    rw [blk, Adv.sw, if_pos (by simp [off, show (256 * j + 167) / 256 = j by omega, i])] at x; cases x
  exact ⟨this, fun r _ y => this.not_sl fun c m => (q c m).trans_le y⟩
#print axioms census
end RecursiveVerifier.CounterCensus
