import Ogive.Witness.Signed
import Ogive.Witness.Algebra
/-! # The steps of three signers at zero -/
noncomputable section
namespace Ogive.Witness.Run3
open Classical Common Function Three
open Rime.Live.Sign (ev ev_bind ev_each ev_map ev_pure ev_ite any)
open Finset hiding image
attribute [local irreducible] picks pick₀ mu₀ w₀ digest

abbrev Γ : Setting := toy 3
def S : Three.Seats Γ := ![0, 1, 2]
def pid : Hash := any (unif Hash)
theorem seated : Seated .three S := by show StrictMono S; decide
theorem hidden (g) : Hidden S g := by
  intro h; obtain ⟨p, -, e⟩ := mem_image.1 h; revert p; decide
def pool (p : Fin 3) (next used : ℕ) : Three.Pool Γ := ⟨S, p, pid, 16, next, 16, used, 0, 0⟩
def r : Ask .three Γ := request pid S 0 3
def atts : List Attempt := [att pid pid 0, att pid pid 1, att pid pid 2]
def places : List (ℕ × Attempt × Pick) := (List.range 3).map fun m => (m, att pid pid m, pick₀)
def o (_ : Fin 3) : Counts Γ := below 3 fun _ => 1
def b (g : Fin 3) (k : Fin 64) (v : Γ.ρ.Circle) : ZMod 2 := if g = 0 ∧ k.val < 3 then row.verdict (if k.val = 0 then 0 else 3) 0 v else 0
def st (p : Fin 3) : Stage Γ := ⟨places, 0, update o (p + 1) 0⟩
def l (x : Phase Γ) : Listed (After Γ) := ⟨pid, mu₀, atts, 0, x⟩
def K₀ (p : Fin 3) : Three.Keeper Γ := Keeper.empty.keep pid (pool p 0 0)
def K₁ (p : Fin 3) : Three.Keeper Γ := ((K₀ p).setPool pid (pool p 3 0)).setBlock (pid, 0) (some (.committed 3))
def K₂ (p : Fin 3) : Three.Keeper Γ := (K₁ p).setBlock (pid, 0) (some (.opened 3 0 0 0))
def K₃ (p : Fin 3) : Three.Keeper Γ := ((K₂ p).setBlock (pid, 0) none).release atts
def K₄ (p : Fin 3) : Three.Keeper Γ := { (K₃ p).setList 0 (some (l .listed)) with free := fun x => if x ∈ r.places then none else (K₃ p).free x }
def K₅ (p : Fin 3) : Three.Keeper Γ := ((K₄ p).setPool pid (pool p 3 3)).setList 0 (some (l (.scored 0 0 0 3 (st p))))
def K₆ (p : Fin 3) : Three.Keeper Γ := (K₅ p).setList 0 (some (l (.released 0 1)))
def K₇ (p : Fin 3) : Three.Keeper Γ := ((K₆ p).setList 0 none).release (atts.drop 2)
theorem own_eq {α : Type} [Zero α] (p : Fin 3) (x : Fin 3 → Three.Code Γ α) (v : Fin 3 → α) (h : ∀ g, ev zeros (x g) = v g) :
    ev zeros (own p x) = update v (p + 1) 0 := by
  funext g; simp only [own, ev_each, ev_ite, h, ev_pure, update_apply]
theorem staged_eq {α : Type} [Zero α] (x : Fin 64 → ℕ × Attempt × Pick → Three.Code Γ α) (v : Fin 64 → α) (h : ∀ k y, ev zeros (x k y) = v k) :
    ev zeros (staged places x) = below 3 v := by
  funext k; simp only [staged, ev_each, below]
  split_ifs with c
  · rw [List.getElem?_eq_getElem (by simpa [places] using c)]; exact h ..
  · rw [List.getElem?_eq_none (by simpa [places] using c)]; rfl
theorem tries_eq : tries pid pid 3 = atts := by
  have : (List.finRange 64).filter (·.val < 3) = [0, 1, 2] := by decide
  rw [tries, this]; rfl
theorem pools₀ (p) : (K₀ p).pools pid = some (pool p 0 0) := by simp [K₀, Keeper.keep, Keeper.empty]
theorem pools₁ (p) : (K₁ p).pools pid = some (pool p 3 0) := by simp [K₁, Keeper.setBlock, Keeper.setPool]
theorem ev_list (k : Three.Keeper Γ) (p : Fin 3) (used) (rq : Ask .three Γ) (xs : List Attempt) (pk) (h : k.pools pid = some (pool p 3 used)) (e : rq.pid = pid ∧ rq.S = S ∧
    rq.approvers = univ.image S ∧ rq.w = 0) (n : 1 ≤ rq.places.length ∧ rq.places.length ≤ 64 ∧ rq.places.Nodup ∧ ∀ x ∈ rq.places, x.1 = pid)
    (fr : rq.places.mapM k.free = some xs) (new : k.lists 0 = none) : ev zeros (Three.list k pk rq).run =
      some (0, 0, { k.setList 0 (some ⟨pid, mu₀, xs, 0, .listed⟩) with free := fun x => if x ∈ rq.places then none else k.free x }) := by
  have c : #(univ.image S) = 3 := by rw [card_image_of_injective _ seated.injective]; rfl
  have pl : ∀ x ∈ rq.places, ∃ P' ∈ k.pools x.1, P'.S = S := fun x hx => ⟨_, by rw [n.2.2.2 x hx]; exact h, rfl⟩
  have hz : ev zeros (own p fun g => halfOf pid S 0 g p) = 0 := (own_eq p _ 0 fun _ => rfl).trans (update_eq_self ..)
  simp only [Three.list, Ogive.list, ev_oBind, ev_need, e.1, h, Option.bind_some, ev_test, fr, ev_up, ev_digest, ev_H, low, new, if_true, ev_oPure, pool]
  rw [if_pos ⟨n.1, n.2.1, e.2.1, e.2.2.1.le, by rw [e.2.2.1]; exact c, e.2.2.2, trivial⟩, Option.bind_some, if_pos ⟨n.2.2.1, pl⟩]
  simp only [Option.bind_some, hz]
theorem free₃ (p) : r.places.mapM (K₃ p).free = some atts := by
  simp [r, request, K₃, Keeper.release, atts, att, List.range_succ]
theorem ev_pieces (p used) : ev zeros (pieces pid (pool p 3 used) (st p)) = update b (p + 1) 0 := own_eq p _ _ fun g => by
  refine (staged_eq _ (fun k v => if g = 0 then row.verdict (if k.val = 0 then 0 else 3) 0 v else 0) fun k _ => ?_).trans ?_
  · have : last S = 0 := if_pos (hidden 0)
    by_cases e : g = 0 <;> simp [piece, pool, st, this, e, loose, mask, hidden, low, keyed] <;> rfl
  · funext k v; by_cases c : k.val < 3 <;> simp [below, b, c]
theorem ev_score (p) : ev zeros (score 0 0 0 (K₄ p) 0 (.first 3 0 0)) = (some (o p, 0, tables 3 p (update o (p + 1) 0) (update b (p + 1) 0) 0), K₅ p) := by
  have hl : (K₄ p).lists 0 = some (l .listed) := by simp [K₄, Keeper.setList]
  have hp : (K₄ p).pools pid = some (pool p 3 0) := by simp [K₄, K₃, K₂, Keeper.setList, Keeper.release, Keeper.setBlock, pools₁]
  have h0 : ev zeros (own p (halves pid S 0)) = 0 := (own_eq p _ 0 fun g => by
    have z (q : Fin 3) : ev zeros (if Form.three.Holds q g then halfOf pid S 0 g q else pure 0) = 0 := by split <;> rfl
    simp only [halves, ev_map, ev_each, z, sum_const_zero]; rfl).trans (update_eq_self ..)
  have pk : ev zeros (picks (f := .three) (Γ := Γ) 0 0 0 (l .listed) 0 0 3) = places :=
    ev_picks _ _ _ _ 3 _ (fun m hm => by interval_cases m <;> rfl) fun _ => rfl
  have ho : ev zeros (own p fun g => staged places fun m x => do
      pure ((← mask pid S ⟨0, 0⟩ (0 + m) g) + (← count 0 0 S x.2.1 x.2.2.c g))) = update o (p + 1) 0 :=
    own_eq p _ _ fun g => staged_eq _ _ fun k y => by
      rw [ev_bind, ev_bind, show ev zeros (count 0 0 S y.2.1 y.2.2.c g) = 1 from rfl, mask, if_pos (hidden g)]; exact zero_add _
  have hx (d) : ev zeros (own p fun g => stream pid S g (.stage d)) = 0 := (own_eq p _ 0 fun _ => rfl).trans (update_eq_self ..)
  have hv (g) : ev zeros (veils pid (pool p 3 0) 0 places 0 g) = 0 := (staged_eq _ 0 fun _ _ => rfl).trans (below_zero _)
  have ne : p ≠ p + 1 := by fin_cases p <;> decide
  have he : ev zeros (enter 0 (l .listed) (pool p 3 0) (.first 3 0 0)).run = some (3, 0, 0, 0, 0, 0) := by
    simp only [enter, l, ev_oBind, ev_up, ev_test, Option.bind_some]
    erw [h0, if_pos (update_eq_self ..)]; rfl
  simp only [score, ev_orElse, ev_oBind, ev_need, hl, Option.bind_some, show (l .listed).pid = pid from rfl, hp, he, ev_test, ev_up]
  rw [if_pos (by simp [l, atts, pool]), Option.bind_some]
  simp only [ev_bind, ev_H, low, pk, show (pool p 3 0).more.named = ⟨0, 0⟩ from rfl, show (pool p 3 0).p = p from rfl,
    show (pool p 3 0).S = S from rfl, ho, hx, hv, ev_pure, Option.elim_some, update_of_ne ne, add_zero]
  erw [ev_pieces p 0]; rfl
theorem ev_release (p) : ev zeros (release 0 0 (S p) (K₅ p) 0 2 (o p)) = (some 0, K₆ p) := by
  have hl : (K₅ p).lists 0 = some (l (.scored 0 0 0 3 (st p))) := by simp [K₅, Keeper.setList]
  have hp : (K₅ p).pools pid = some (pool p 3 3) := by simp [K₅, Keeper.setList, Keeper.setPool]
  have hc (c) : ev zeros (claim pid (pool p 3 3) 0 (st p) (o p) c 2).run = some 0 := by
    simp only [claim, ev_oBind, ev_test, ev_up, ev_H, low]
    rw [if_pos (by funext k; by_cases c : k.val < 3 <;> simp [o, below, st, places, c])]; rfl
  have hz : ev zeros (own p fun g => (fun y => response (y.getD 0).1 pick₀.c (triple 0 S g)) <$> nonce 0 pid S pid 1 g) = 0 :=
    (own_eq p _ 0 fun g => by
      rw [ev_map, show ev zeros (nonce 0 pid S pid 1 g : Three.Code Γ _) = some 0 from rfl]; funext e; simp [response, triple, scale_zero]).trans (update_eq_self ..)
  have cd : coded p 0 0 = 0 := by
    have h (u) : half 640 u (0 : Vec 5 (ZMod p')) = 0 := rfl
    fin_cases p <;> simp [coded, Form.part, h]
  have cv : ev zeros (covered pid S p 0) = 0 := by funext g; simp [covered, stream, low, keyed, ev_ite]
  simp only [release, ev_orElse, ev_oBind, ev_need, hl, Option.bind_some, show ∀ x, (l x).pid = pid from fun _ => rfl, hp,
    show (l (.scored 0 0 0 3 (st p))).more.phase = .scored 0 0 0 3 (st p) from rfl, ev_test, show (1 : ℕ) ≤ 2 from by decide, if_true,
    show (st p).places[2 - 1]? = some (1, att pid pid 1, pick₀) from rfl, hc, ev_up, ev_bind, ev_H, ev_F, low, keyed, sealOf, ev_pure, add_zero,
    show (pool p 3 3).p = p from rfl, show (pool p 3 3).S = S from rfl, Option.elim_some]
  erw [hz, cd, cv]; rfl
theorem reclaim_eq (p) : reclaim (K₆ p) 0 0 = (some (), K₇ p) := by simp [reclaim, K₆, Keeper.setList, l, K₇]
theorem word_eq (e : Fin 64) (he : e.val < 3) :
    (∑ p, Front.share p o (tables 3 p (update o (p + 1) 0) (update b (p + 1) 0) 0)) e = if e.val = 0 then 0 else 1 := by
  have t (p : Fin 3) : tables 3 p (update o (p + 1) 0) (update b (p + 1) 0) (0 : Fin 3 → Masks Γ) = tables 3 p o b 0 := by
    have : p ≠ p + 1 ∧ p + 2 ≠ p + 1 := by fin_cases p <;> decide
    simp only [tables, update_of_ne this.1, update_of_ne this.2]
  simp only [t]
  rw [(stageNeeds Γ 3 o b 0 e he).1 fun _ => rfl]
  simp only [bitAt, Fin.sum_univ_three, b, he, o, below, if_true]
  split_ifs <;> simp_all <;> decide
end Ogive.Witness.Run3
