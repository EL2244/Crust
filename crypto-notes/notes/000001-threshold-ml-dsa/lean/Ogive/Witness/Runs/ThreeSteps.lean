import Ogive.Witness.Runs.View
import Ogive.Witness.Algebra
/-! # The steps of three signers on any keeper, at the oracles that give zeros -/
noncomputable section
namespace Ogive.Witness.Runs
open Classical Common Function Three
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_ite)
open Finset hiding image
attribute [local irreducible] picks pick₀ mu₀ digest
variable {π : Plan} {S : Three.Seats π.Γ} {α β : Type}

abbrev Places := List (ℕ × Attempt × Pick)
def o (s : ℕ) (_ : Fin 3) : Counts π.Γ := below s fun _ => π.δ.cnt
variable (S) in
def b (kit s : ℕ) (g : Fin 3) (k : Fin 64) (v : π.ρ.Circle) : ZMod 2 := if g = last S ∧ k.val < s then π.ρ.verdict (number π (kit + k)) 0 v else 0
def st (p : Fin 3) (l : Places) (kit : ℕ) : Stage π.Γ := ⟨l, kit, update (o l.length) (p + 1) 0⟩
variable (S) in
def tab (p : Fin 3) (kit s : ℕ) : Tables π.Γ := tables s p (update (o s) (p + 1) 0) (update (b S kit s) (p + 1) 0) 0
theorem own_eq [Zero α] (p : Fin 3) (x : Fin 3 → Three.Code π.Γ α) (v : Fin 3 → α) (h : ∀ g, ev zeros (x g) = v g) : ev zeros (own p x) = update v (p + 1) 0 := by
  funext g; simp only [own, ev_each, ev_ite, h, ev_pure, update_apply]
theorem own_zero [Zero α] (p : Fin 3) (x : Fin 3 → Three.Code π.Γ α) (h : ∀ g, ev zeros (x g) = 0) : ev zeros (own p x) = 0 :=
  (own_eq p x 0 h).trans (update_eq_self ..)
theorem staged_eq [Zero α] (l : List β) (x : Fin 64 → β → Three.Code π.Γ α) (v : Fin 64 → α) (h : ∀ k y, ev zeros (x k y) = v k) :
    ev zeros (staged l x) = below l.length v := by
  funext k; simp only [staged, ev_each, below]
  split_ifs with c
  · rw [List.getElem?_eq_getElem c]; exact h ..
  · rw [List.getElem?_eq_none (not_lt.1 c)]; rfl
theorem ev_mask (pid n g) : ev zeros (mask pid S ⟨0, 0⟩ n g) = 0 := by unfold mask; split <;> rfl
theorem ev_pieces (pid p next used l kit x) : ev zeros (pieces pid (pool S p next used) ⟨l, kit, x⟩) = update (b S kit l.length) (p + 1) 0 := own_eq p _ _ fun g => by
  have lo (n g) : ev zeros (loose pid S ⟨0, 0⟩ n g) = 0 := by unfold loose; split <;> rfl
  refine (staged_eq _ _ (fun k v => if g = last S then π.ρ.verdict (number π (kit + k)) 0 v else 0) fun k _ => ?_).trans ?_
  · by_cases e : g = last S <;> simp only [piece, pool, e, if_true, if_false, ev_bind, ev_each, lo, ev_pure, ev_F, low, keyed, Pi.zero_apply, add_zero]
    · erw [sum_eq_zero fun g _ => ev_mask _ _ g]
    · rfl
  · funext k v; by_cases c : k.val < l.length <;> simp [below, b, c]
variable (k : Three.Keeper π.Γ) (p : Fin 3)
theorem ev_list {ap : Finset π.Γ.Party} (T : ap ⊆ univ.image S ∧ #ap = π.T) (used) (r : Ask .three π.Γ) (xs : List Attempt) (pk) (h : k.pools r.pid = some (pool S p 3 used))
    (e : r.S = S ∧ r.approvers = ap ∧ r.w = 0) (n : 1 ≤ r.places.length ∧ r.places.length ≤ 64 ∧ r.places.Nodup)
    (pl : ∀ x ∈ r.places, ∃ P ∈ k.pools x.1, P.S = S) (fr : r.places.mapM k.free = some xs) (new : k.lists 0 = none) : ev zeros (Three.list k pk r).run =
      some (0, 0, { k.setList 0 (some ⟨r.pid, mu₀, xs, 0, .listed⟩) with free := fun x => if x ∈ r.places then none else k.free x }) := by
  simp only [Three.list, Ogive.list, ev_oBind, ev_need, h, Option.bind_some, ev_test, fr, ev_up, ev_digest, ev_H, low, new, if_true, ev_oPure, pool]
  rw [if_pos ⟨n.1, n.2.1, e.1, e.2.1 ▸ T.1, e.2.1 ▸ T.2, e.2.2, trivial⟩, Option.bind_some, if_pos ⟨n.2.2, pl⟩]
  simp only [Option.bind_some, own_zero p (fun g => halfOf r.pid S 0 g p) fun _ => rfl]
theorem ev_claim (pid used l kit claimed n) : ev zeros (claim pid (pool S p 3 used) 0 (st p l kit) (o l.length p) claimed n).run = some 0 := by
  simp only [claim, ev_oBind, ev_test, ev_up, ev_H, low]
  rw [if_pos (by funext k; by_cases c : k.val < l.length <;> simp [o, below, st, c])]; rfl
theorem enter_first (pid xs used n kit) : ev zeros (enter 0 ⟨pid, mu₀, xs, 0, .listed⟩ (pool S p 3 used) (.first n kit 0)).run = some (n, kit, 0, 0, 0, 0) := by
  have h0 : ev zeros (own p (halves pid S 0)) = 0 := own_zero p _ fun g => by
    have z (q : Fin 3) : ev zeros (if Form.three.Holds q g then halfOf pid S 0 g q else pure 0) = 0 := by split <;> rfl
    simp only [halves, ev_map, ev_each, z, sum_const_zero]
  simp only [enter, ev_oBind, ev_up, ev_test, Option.bind_some]
  erw [h0, if_pos (update_eq_self ..)]; rfl
theorem enter_later (pid xs used n kit done l kit') : ev zeros (enter 0 ⟨pid, mu₀, xs, 0, .scored 0 0 0 done (st p l kit')⟩ (pool S p 3 used)
    (.later n kit (o l.length p))).run = some (n, kit, 0, 0, 0, done) := by
  simp only [enter, ev_oBind, ev_claim, Option.bind_some, ev_oPure]
omit k p in
theorem ev_count (x c g) : ev zeros (count (Γ := π.Γ) 0 0 S x c g) = π.δ.cnt := by
  rw [count, ev_bind, ev_nonce, show triple (0 : π.Γ.Party → Pair) S g = 0 from by simp [triple]]
  exact π.δ.count c
theorem ev_score {l : Listed (After π.Γ)} {used r n kit done xs} (hl : k.lists 0 = some l) (hp : k.pools l.pid = some (pool S p 3 used))
    (he : ev zeros (enter 0 l (pool S p 3 used) r).run = some (n, kit, 0, 0, 0, done)) (c : 1 ≤ n ∧ done + n ≤ l.places.length ∧ used ≤ kit ∧ kit + n ≤ 16)
    (pk : ev zeros (picks (f := .three) (Γ := π.Γ) 0 0 0 l 0 done n) = xs) : ev zeros (score 0 0 0 k 0 r) = (some (o xs.length p, 0, tab S p kit xs.length),
      (k.setPool l.pid (pool S p 3 (kit + xs.length))).setList 0 (some { l with more := ⟨0, .scored 0 0 0 (done + n) (st p xs kit)⟩ })) := by
  have ho : ev zeros (own p fun g => staged xs fun m x => do
      pure ((← mask l.pid S ⟨0, 0⟩ (kit + m) g) + (← count 0 0 S x.2.1 x.2.2.c g))) = update (o xs.length) (p + 1) 0 :=
    own_eq p _ _ fun g => staged_eq _ _ _ fun k y => by
      rw [ev_bind, ev_bind, ev_count, ev_mask, ev_pure, zero_add]
  have hx (d) : ev zeros (own p fun g => stream l.pid S g (.stage d)) = 0 := own_zero p _ fun _ => rfl
  have hv (g) : ev zeros (veils l.pid (pool S p 3 used) 0 xs kit g) = 0 := (staged_eq _ _ 0 fun _ _ => rfl).trans (below_zero _)
  have ne : p ≠ p + 1 := by fin_cases p <;> decide
  simp only [score, ev_orElse, ev_oBind, ev_need, hl, Option.bind_some, hp, he, ev_test, ev_up]
  erw [if_pos c, Option.bind_some]
  simp only [ev_bind, ev_H, low, pk, show (pool S p 3 used).more.named = ⟨0, 0⟩ from rfl, show (pool S p 3 used).p = p from rfl,
    show (pool S p 3 used).S = S from rfl, ho, hx, hv, ev_pure, Option.elim_some, update_of_ne ne, add_zero, ev_pieces]
  rfl
theorem ev_release {pid ys used n done xs kit called x} (i) (hl : k.lists 0 = some ⟨pid, mu₀, ys, 0, .scored 0 0 0 done (st p xs kit)⟩)
    (hp : k.pools pid = some (pool S p 3 used)) (hx : xs[n]? = some (called, x, pick₀)) :
    ev zeros (release 0 0 i k 0 (n + 1) (o xs.length p)) = (some 0, k.setList 0 (some ⟨pid, mu₀, ys, 0, .released 0 called⟩)) := by
  have hz : ev zeros (own p fun g => (fun y => response (y.getD 0).1 pick₀.c (triple 0 S g)) <$> nonce 0 x.pid S x.toss x.j g) = 0 := own_zero p _ fun g => by
    rw [ev_map, ev_nonce]; funext e; simp [response, triple, scale_zero]
  have cd : coded p 0 0 = 0 := by
    have h (u) : half 640 u (0 : Vec 5 (ZMod p')) = 0 := rfl
    fin_cases p <;> simp [coded, Form.part, h]
  have cv : ev zeros (covered pid S p 0) = 0 := by funext g; simp [covered, stream, low, keyed, ev_ite]
  simp only [release, ev_orElse, ev_oBind, ev_need, hl, Option.bind_some, hp, ev_test, Nat.le_add_left, if_true, Nat.add_sub_cancel,
    show (st (π := π) p xs kit).places = xs from rfl, hx, ev_claim, ev_up, ev_bind, ev_H, ev_F, low, keyed, sealOf, ev_pure, add_zero,
    show (pool S p 3 used).p = p from rfl, show (pool S p 3 used).S = S from rfl, Option.elim_some]
  erw [hz, cd, cv]; rfl
omit k p in
theorem word_eq (kit s) (e : Fin 64) : (∑ p, Front.share p (o s) (tab S p kit s)) e =
    if e.val < s then π.ρ.verdict (number π (kit + e)) 0 (π.δ.cnt + π.δ.cnt + π.δ.cnt + π.ρ.lo) else 0 := by
  have t (p : Fin 3) : tab S p kit s = tables s p (o s) (b S kit s) 0 := by
    have : p ≠ p + 1 ∧ p + 2 ≠ p + 1 := by fin_cases p <;> decide
    simp only [tab, tables, update_of_ne this.1, update_of_ne this.2]
  simp only [t]
  split_ifs with he
  · rw [(stageNeeds π.Γ s (o s) (b S kit s) 0 e he).1 fun _ => rfl]
    simp [bitAt, b, he, o, below, Fin.sum_univ_three (f := fun _ => (π.δ.cnt : π.ρ.Circle)), -sum_const]
  · simp only [Front.share, Finset.sum_apply, Pi.add_apply]
    refine sum_eq_zero fun p _ => sum_eq_zero fun k _ => ?_
    by_cases hs : k.val < s <;> simp [tables, below, clip, hs, he]
end Ogive.Witness.Runs
