import MoulinMajority.Sealed.Adaptive.Moves.Witness.Chosen
/-! # A chosen table near any table -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
open Classical Finset Common Common.Threshold
open Function hiding eval
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X Finds)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.ByteMove.Hand (pick pick_eq streamOf)
open MoulinMajority.Approvals (encode_head label_short)
open MoulinMajority.OnBytes.Witness (tbWide)
variable {G : Setup} (o : Tables G) (g : (z : Ora) → z.Ans) (A : Table G) (y : List Bytes) (R : Party G → Party G → Dig)

/-- The input f names the stream of the pair and the use in x, under the run key of this pair. -/
def SpellsAt (f : Fun) (x : Party G × Party G × Use × Bool) : Prop :=
  (x.1 ∈ G.members 0 ∧ x.2.1 ∈ (G.members 0).erase x.1) ∧ streamIn (G := G) (R x.1 x.2.1) (.inl (G.point x.1), .inl (G.point x.2.1)) x.2.2.1 x.2.2.2 = some f
/-- The table o, changed at the chosen inputs for the parts y and the run keys R. -/
def near : Tables G
  | .inl z => g z
  | .inr (.inl (.hash u)) => if ∃ l, u = encode (label "rid" :: (y ++ l)) then (0 : Dig) else o (.inr (.inl (.hash u)))
  | .inr (.inl (.g w u)) => if w = label "draw" then tbWide else if ∃ x, SpellsAt R (.g w u) x then pick (SpellsAt R (.g w u)) fun x => streamOf x.2.2.2 (A x.1 x.2.1 x.2.2.1)
      else o (.inr (.inl (.g w u)))
  | .inr (.inl (.prf k w u)) => if w = label "pad" then pick (Pads u) fun x => streamOf x.2.2 (A x.1 x.2.1 .online) else o (.inr (.inl (.prf k w u)))
  | .inr (.inr z) => o (.inr (.inr z))
variable {o g A y R}
theorem near_hash (u) : near o g A y R (.inr (.inl (.hash u))) = if ∃ l, u = encode (label "rid" :: (y ++ l)) then (0 : Dig) else o (.inr (.inl (.hash u))) := rfl
theorem near_xof (w u) : near o g A y R (.inr (.inl (.g w u))) = if w = label "draw" then tbWide else if ∃ x, SpellsAt R (.g w u) x then
    pick (SpellsAt R (.g w u)) fun x => streamOf x.2.2.2 (A x.1 x.2.1 x.2.2.1) else o (.inr (.inl (.g w u))) := rfl
theorem near_prf (k w u) : near o g A y R (.inr (.inl (.prf k w u))) =
    if w = label "pad" then pick (Pads u) fun x => streamOf x.2.2 (A x.1 x.2.1 .online) else o (.inr (.inl (.prf k w u))) := rfl
theorem spellsAt_one (hG : G.Fit) (f) (x x' : Party G × Party G × Use × Bool) (h : SpellsAt R f x) (h' : SpellsAt R f x') : x = x' := by
  obtain ⟨i, j, a, b⟩ := x; obtain ⟨i', j', a', b'⟩ := x'
  obtain ⟨⟨mi, mj⟩, e⟩ := h; obtain ⟨⟨mi', mj'⟩, e'⟩ := h'
  have s (k : Party G) : G.point k ≤ 128 := (hG.1 k).2
  have back {k k' : Party G} (v : k ∈ G.members 0) (v' : k' ∈ G.members 0) (e : Fin.ofNat (2 ^ 16) (G.point k) = Fin.ofNat (2 ^ 16) (G.point k')) : k = k' := by
    have := congrArg Fin.val e; have := s k; have := s k'
    simp only [Fin.val_ofNat] at *
    exact (hG.2 0).1.injOn v v' (by omega)
  simp only [streamIn] at e e'
  rw [if_pos ⟨(s _).trans (by norm_num), (s _).trans (by norm_num)⟩] at e e'
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨y', hy', e'⟩ := Option.map_eq_some_iff.1 e'
  obtain ⟨e₁, e₂⟩ := Fun.g.inj e'
  have := Adaptive.OnBytes.Byte.inputs_apart _ _ _ _ hy hy' e₁.symm (encode_head (by simp) (by simp) e₂).2.symm
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl, rfl, p, q⟩ := this
  exact Prod.ext (back mi mi' p) (Prod.ext (back (mem_of_mem_erase mj) (mem_of_mem_erase mj') q) rfl)
theorem near_stream (hG : G.Fit) {i j} (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i) (a b) :
    Draws (near o g A y R) (streamIn (G := G) (R i j) (.inl (G.point i), .inl (G.point j)) a b) b (A i j a) := draws_of fun f w => by
  have s : SpellsAt R f (i, j, a, b) := ⟨⟨mi, mj⟩, w⟩
  have w : streamIn (G := G) (R i j) (.inl (G.point i), .inl (G.point j)) a b = some f := w
  simp only [streamIn] at w
  split_ifs at w
  obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 w
  have nd : label z.1 ≠ label "draw" := by
    rw [Adaptive.OnBytes.Byte.input_eq] at hz
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hz
    have := not_draw (a, b)
    rw [ht] at this
    simpa using this
  refine congrArg nth ((near_xof (label z.1) (encode (List.ofFn (R i j) :: z.2))).trans ((if_neg nd).trans ((if_pos ⟨_, s⟩).trans ?_)))
  exact pick_eq (fun x : Party G × Party G × Use × Bool => streamOf x.2.2.2 (A x.1 x.2.1 x.2.2.1)) (spellsAt_one hG (.g (label z.1) (encode (List.ofFn (R i j) :: z.2)))) (x := (i, j, a, b)) s
theorem near_pad (hG : G.Fit) {i j} (mi : i ∈ G.members 0) (mj : j ∈ G.members 0) (k b) :
    Draws (near o g A y R) (padIn (G := G) k 0 (.inl (G.point i), .inl (G.point j)) b) b (A i j .online) := draws_of fun f w => by
  have w : padIn (G := G) k 0 (.inl (G.point i), .inl (G.point j)) b = some f := w
  have := (hG.1 i).2; have := (hG.1 j).2
  rw [padIn, inParts, if_pos (by omega)] at w
  cases w
  exact congrArg nth ((near_prf ..).trans ((if_pos rfl).trans (pick_eq (x := (i, j, b)) _ (pads_one hG _) ⟨⟨mi, mj⟩, rfl⟩)))
theorem lead_prf {w : String} (ne : label w ≠ label "pad") (n k u) : lead (near o g A y R) n (prfIn k w u) = lead o n (prfIn k w u) :=
  funext fun c => congrArg (fun s : Stream => nth s c) ((near_prf ..).trans (if_neg ne))
theorem lead_other {w : String} {u} (ne : ¬ ∃ l, encode (label w :: u) = encode (label "rid" :: (y ++ l))) : lead (near o g A y R) 64 (hashIn w u) = lead o 64 (hashIn w u) :=
  funext fun c => congrArg (fun s : Dig => nth s c) ((near_hash ..).trans (if_neg ne))
variable {K : MoulinMajority.Kem} {h x : Party G → Dig} {t : Task G} {u : List Bytes} {i j : Party G}
theorem near_draw : drawOf t (near o g A y R) h u i = drawOf t o h u i := lead_prf (by decide +kernel) ..
theorem near_capsule : capsule K t (near o g A y R) h x u i j = capsule K t o h x u i j := by
  unfold capsule; dsimp only
  rw [near_draw, lead_prf (w := "sealed secret") (by decide +kernel), lead_prf (w := "sealed coins") (by decide +kernel)]
theorem near_name : nameOf K t (near o g A y R) h x u i j = nameOf K t o h x u i j := by
  unfold nameOf; dsimp only
  rw [near_capsule, near_capsule, lead_other (w := "task") fun ⟨_, e⟩ => absurd (encode_head label_short label_short e).1 (by decide +kernel)]
theorem near_key : trueKey K t (near o g A y R) h x u i j = trueKey K t o h x u i j := by
  unfold trueKey; dsimp only
  rw [near_name, near_capsule, near_capsule, near_prf, near_prf, if_neg (by decide +kernel), if_neg (by decide +kernel)]
theorem near_run : runKey K (near o g A y R) h x u i j = runKey K o h x u i j := by
  unfold runKey
  rw [near_key, lead_prf (w := "run") (by decide +kernel)]
theorem chosenNear : ChosenNear := fun G hG T K o h x g A _ => by
  intro y
  have cx (ρ) : hashAt T K (near o g A y (runKey K o h x y)) x ρ = hashAt T K o x ρ :=
    congrArg List.ofFn (lead_other fun ⟨_, e⟩ => absurd (encode_head label_short label_short e).1 (by decide +kernel))
  refine ⟨near o g A y (runKey K o h x y), ?_, fun k w u ne => if_neg ne, fun w u ne far => (if_neg ne).trans (if_neg ?_),
    fun u ne => if_neg fun ⟨l, e⟩ => ne l e, fun _ => rfl, cx, fun _ _ _ _ => near_capsule, fun key u name v w => ?_⟩
  · unfold Chosen
    rw [cx]
    refine ⟨fun _ => rfl, fun l => funext fun c => ?_, fun k => ?_, fun i mi j mj => ?_⟩
    · exact (congrArg (fun s : Dig => nth s c) ((near_hash ..).trans (if_pos ⟨l, rfl⟩))).trans (dif_pos c.2)
    · exact (congrArg wideOf (funext fun _ => (near_xof ..).trans (if_pos rfl))).trans MoulinMajority.Sealed.Keys.wideOf_zero
    · intro k n rk b
      rw [show rk = runKey K o h x y i j from near_run]
      exact ⟨fun a => near_stream hG.1 mi mj a b, near_pad hG.1 mi (mem_of_mem_erase mj) k b⟩
  · rintro ⟨⟨i, j, a, b⟩, ⟨mi, mj⟩, e⟩
    simp only [streamIn] at e
    split_ifs at e
    obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.1 e
    exact far i mi j mj _ (Fun.g.inj e).2.symm
  · unfold ridOf
    simp only [near_draw, lead_prf (w := "sealed nonce") (by decide +kernel)]
    exact lead_other fun ⟨_, c⟩ => absurd (encode_head (by decide) (by decide) (encode_head (by decide) (by decide) (encode_head label_short label_short c).2).2).1 (by decide)
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making.Witness
