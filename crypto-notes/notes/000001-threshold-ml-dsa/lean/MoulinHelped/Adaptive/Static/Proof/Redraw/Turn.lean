-- Counterpart under static corruption: `MoulinHelped.Proof.Redraw.Turn`.
import MoulinHelped.Adaptive.Static.Proof.AlgPad
import MoulinHelped.Adaptive.Static.Proof.Redraw.Plan
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup}

instance : AddCommGroup PairStreams := Pi.addCommGroup
instance : AddCommGroup (Table G) := Pi.addCommGroup
instance : AddCommGroup (Party G → Vals) := Pi.addCommGroup
theorem lin_neg {V : Type} [AddCommGroup V] [Module Twin V] (f : V →ₗ[Twin] Table G) (x : V) : f (-x) = -f x := f.map_neg x

def SameAt (u : Use) (T T' : Table G) : Prop := ∀ i j, T' i j u = T i j u
theorem SameAt.keys {u : Use} {T T' : Table G} (h : SameAt u T T') (S : SessionView G) (j k : Party G) :
    ((S.holds T' j).streams k).1 u = ((S.holds T j).streams k).1 u ∧ ((S.holds T' j).streams k).2 u = ((S.holds T j).streams k).2 u := by
  unfold SessionView.holds
  dsimp only
  rcases (S.own j).1.named k with _ | y
  · by_cases hk : k ∈ G.corrupt <;> simp [hk, h j k, h k j]
  · simp
theorem SameAt.pad {u : Use} {T T' : Table G} (h : SameAt u T T') (S : SessionView G) (j : Party G) (s : Finset (Party G)) :
    padOver j s (S.holds T' j).streams u = padOver j s (S.holds T j).streams u := by
  simp only [padOver, (h.keys S j _).1, (h.keys S j _).2]
theorem SameAt.curve {b : Bool} {T T' : Table G} (h : SameAt (.point b) T T') (S : SessionView G) (t : Task G) (j : Party G) :
    (S.holds T' j).curve t j b = (S.holds T j).curve t j b := by
  funext x; simp only [PartyState.curve, (h.keys S j _).1]
theorem SameAt.entry {b : Bool} {T T' : Table G} (h : SameAt (.point b) T T') (h' : SameAt (.deal b) T T') (S : SessionView G)
    (P : Plan) (t : Task G) (j : Party G) : P.entry t j (S.holds T' j) b = P.entry t j (S.holds T j) b := by
  funext k; simp only [Plan.entry, h.curve, (h'.keys S j _).1]
theorem SameAt.points {b : Bool} {T T' : Table G} (h : SameAt (.point b) T T') (h' : SameAt (.deal b) T T') (S : SessionView G)
    (P : Plan) (t : Task G) (j : Party G) : P.points t j (S.holds T' j) b = P.points t j (S.holds T j) b := by
  simp only [Plan.points, h.curve, (h.keys S j _).2, (h'.keys S j _).2]
  rfl
theorem SameAt.add {u : Use} {T T' D : Table G} (h : SameAt u T T') (hD : ∀ i j, D i j u = 0) : SameAt u T (T' + D) :=
  fun i j => by simp only [Pi.add_apply, hD, h i j, add_zero]
theorem SameAt.refl (u : Use) (T : Table G) : SameAt u T T := fun _ _ => rfl
theorem lateOf_off (π : Table G) (i j : Party G) {u : Use} (h : u ≠ .online) : lateOf π i j u = 0 := if_neg h
theorem lateOf_neg (π : Table G) : lateOf (-π) = -lateOf π := by
  funext i j u; simp only [lateOf, Pi.neg_apply]; split_ifs <;> simp
theorem pad_late (S : SessionView G) {s : Finset (Party G)} (hS : S.Keyed s s) (T π : Table G) {j : Party G} (hj : j ∈ s \ G.corrupt) :
    padOver j s (S.holds (T + lateOf π) j).streams .online = padOver j s (S.holds T j).streams .online +
      padOver j (s \ G.corrupt) (fun i => (π j i, π i j)) .online := by
  simp only [padOver, if_pos hj, if_pos (mem_sdiff.1 hj).1]
  rw [show (s \ G.corrupt).erase j = (s.erase j).filter (· ∉ G.corrupt) from by ext; simp; tauto, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun k hk => ?_
  obtain ⟨hkj, hks⟩ := mem_erase.1 hk
  rw [holds_add]
  by_cases hkC : k ∈ G.corrupt
  · simp [hkC]
  · have hn := (hS j hj k (mem_sdiff.2 ⟨hks, hkC⟩) (Ne.symm hkj)).1
    simp only [hn, hkC, not_false_eq_true, and_self, if_true, Prod.fst_add, Prod.snd_add, Pi.add_apply, lateOf, nth_add_fun]
    split_ifs <;> abel
theorem SessionView.Keyed.mono {S : SessionView G} {s s' u u' : Finset (Party G)} (h : S.Keyed s s') (hu : u ⊆ s) (hu' : u' ⊆ s') : S.Keyed u u' :=
  fun i hi j hj => h i (sdiff_subset_sdiff hu subset_rfl hi) j (sdiff_subset_sdiff hu' subset_rfl hj)

variable (X : Scene G) (y : Course)
def Scene.showMove (T T' : Table G) (m : ℕ) (i : Party G) : Vals := weightIn X.d.task.dealers.toFinset i •
  ofP (y.term X.P m (X.P.vals X.d.task i (X.crew.holds T i)) - y.term X.P m (X.P.vals X.d.task i (X.crew.holds T' i)))
def Scene.roundMove (δ : Vals) (i : Party G) : Vals :=
  (weightIn X.d.task.rounders i * vanishing X.d.task.committee i * (-1, 1)) • cut (X.P.count X.d.task true) δ
def against (s : Finset (Party G)) (h : Party G) (v : Party G → Vals) (j : Party G) : Vals :=
  cut (2 ^ 21, 2 ^ 21) (if j = h then -∑ i ∈ (s \ G.corrupt).erase h, v i else v j)
structure Scene.Moved (δ : Bool → Vals) (π : Table G) (ε : Party G → Vals) (T T' : Table G) : Prop where
  entry : ∀ j ∉ G.corrupt, ∀ b, X.P.entry X.d.task j (X.crew.holds T' j) b = X.P.entry X.d.task j (X.crew.holds T j) b
  points : ∀ j ∉ G.corrupt, ∀ b, j ∈ X.d.task.dealtTo b → X.P.points X.d.task j (X.crew.holds T' j) b =
    X.P.points X.d.task j (X.crew.holds T j) b + vanishing X.d.task.committee j • cut (X.P.count X.d.task b) (δ b)
  shows : ∀ m : Fin 32, ∀ j ∈ X.d.task.dealers.toFinset \ G.corrupt, padOver j X.d.task.dealers.toFinset (X.crew.holds T' j).streams (.opening m) =
    padOver j X.d.task.dealers.toFinset (X.crew.holds T j).streams (.opening m) + against X.d.task.dealers.toFinset X.h (X.showMove y T T' m) j
  round : ∀ j ∈ X.d.task.rounders \ G.corrupt, padOver j X.d.task.rounders (X.crew.holds T' j).streams .rounding =
    padOver j X.d.task.rounders (X.crew.holds T j).streams .rounding + against X.d.task.rounders X.h (X.roundMove (δ true) + ε) j
  late : ∀ j ∈ X.d.task.parties \ G.corrupt, padOver j X.d.task.parties (X.crew.holds T' j).streams .online =
    padOver j X.d.task.parties (X.crew.holds T j).streams .online + padOver j (X.d.task.parties \ G.corrupt) (fun i => (π j i, π i j)) .online
theorem land_home {t : Task G} (ht : t.Ok) (hn : t.receivers = ∅) (b : Bool) : t.land b = t.committee := by
  cases t with
  | reshare S k ρ => exact absurd rfl ((new_eq_empty ht).1 hn S k ρ)
  | _ => cases b <;> rfl
theorem seats_subset_old {t : Task G} (hn : t.receivers = ∅) (b : Bool) : (t.dealtTo b).toFinset ⊆ t.parties := by
  cases b
  · exact dealers_subset t
  · simp [Task.dealtTo, hn]
theorem Scene.vals_congr {T T' : Table G} (h : ∀ b, SameAt (.point b) T T' ∧ SameAt (.deal b) T T') (i : Party G) :
    X.P.vals X.d.task i (X.crew.holds T' i) = X.P.vals X.d.task i (X.crew.holds T i) := by
  funext b n; simp only [Plan.vals, (h b).1.points (h b).2]
theorem Scene.turns (hs : Shifts) (hp : PadsMove) (hG : G.Ok) (hX : X.Ended) (hn : X.d.task.receivers = ∅) :
    ∃ turn : (Bool → Vals) → Table G → (Party G → Vals) → Table G → Table G, (∀ δ π ε T, X.Moved y δ π ε T (turn δ π ε T)) ∧
      ∀ δ π ε T, turn (-δ) (-π) (-ε) (turn δ π ε T) = T := by
  choose sh off spec using fun b => hs G X.d.task b hG hX.ok
  have lead := leads_mem hG hX.ok hX.leads
  have hD : X.h ∈ X.d.task.dealers.toFinset \ G.corrupt := mem_sdiff.2 ⟨List.mem_toFinset.2 lead.2.2, (mem_sdiff.1 lead.1).2⟩
  have hR : X.h ∈ X.d.task.rounders \ G.corrupt := mem_sdiff.2 ⟨lead.2.1, (mem_sdiff.1 lead.1).2⟩
  choose mv mvOff mvSpec using fun m : Fin 32 => hp G _ (.opening m) _ hD
  obtain ⟨rd, rdOff, rdSpec⟩ := hp G _ .rounding _ hR
  have kD := hX.keyed.mono (dealers_subset _) (dealers_subset _)
  have kR := kD.mono (rounders_subset hG hX.ok) (rounders_subset hG hX.ok)
  have kS (b) := hX.keyed.mono (dealers_subset _) (seats_subset_old hn b)
  let sft (δ : Bool → Vals) (T : Table G) := T + sh false (δ false) + sh true (δ true)
  let pads (δ : Bool → Vals) (T : Table G) := ∑ m : Fin 32, mv m (X.showMove y T (sft δ T) m)
  let turn (δ : Bool → Vals) (π : Table G) (ε : Party G → Vals) (T : Table G) := sft δ T + pads δ T + rd (X.roundMove (δ true) + ε) + lateOf π
  have padsOff (δ T i j u) (hu : ∀ m, u ≠ .opening m) : pads δ T i j u = 0 := by
    simp only [pads, Finset.sum_apply]; exact sum_eq_zero fun m _ => mvOff m _ _ _ _ (hu m)
  have rest (δ π ε T u) (h1 : ∀ m, u ≠ .opening m) (h2 : u ≠ .rounding) (h3 : u ≠ .online) : SameAt u (sft δ T) (turn δ π ε T) :=
    (((SameAt.refl u _).add fun i j => padsOff δ T i j u h1).add fun i j => rdOff _ i j u h2).add fun i j => lateOf_off π i j h3
  have deal (δ π ε T b) : SameAt (.point b) (sft δ T) (turn δ π ε T) ∧ SameAt (.deal b) (sft δ T) (turn δ π ε T) :=
    ⟨rest δ π ε T _ (by simp) (by simp) (by simp), rest δ π ε T _ (by simp) (by simp) (by simp)⟩
  have one (δ T b u) (hu : u = .point b ∨ u = .deal b) : SameAt u (T + sh b (δ b)) (sft δ T) := fun i j => by
    cases b
    · simp only [sft, Pi.add_apply, off true _ i j u (by rcases hu with rfl | rfl <;> simp) (by rcases hu with rfl | rfl <;> simp), add_zero]
    · simp only [sft, Pi.add_apply, off false _ i j u (by rcases hu with rfl | rfl <;> simp) (by rcases hu with rfl | rfl <;> simp), add_zero]
  have still (δ T u) (h1 : ∀ b, u ≠ .point b) (h2 : ∀ b, u ≠ .deal b) : SameAt u T (sft δ T) :=
    ((SameAt.refl u T).add fun i j => off _ _ i j u (h1 _) (h2 _)).add fun i j => off _ _ i j u (h1 _) (h2 _)
  have move (δ π ε T m) : X.showMove y T (turn δ π ε T) m = X.showMove y T (sft δ T) m := by
    funext i; simp only [Scene.showMove, X.vals_congr (deal δ π ε T)]
  refine ⟨turn, fun δ π ε T => ⟨fun j hj b => ?_, fun j hj b hb => ?_, fun m j hj => ?_, fun j hj => ?_, fun j hj => ?_⟩,
    fun δ π ε T => ?_⟩
  · rw [(deal δ π ε T b).1.entry (deal δ π ε T b).2, (one δ T b _ (.inl rfl)).entry (one δ T b _ (.inr rfl))]
    exact ((spec b X.crew rfl hX.fits (kS b) T (δ b)).1 j hj).1
  · rw [(deal δ π ε T b).1.points (deal δ π ε T b).2, (one δ T b _ (.inl rfl)).points (one δ T b _ (.inr rfl)),
      ← land_home hX.ok hn b]
    exact ((spec b X.crew rfl hX.fits (kS b) T (δ b)).1 j hj).2 hb
  · have e : SameAt (.opening m) (T + mv m (X.showMove y T (sft δ T) m)) (turn δ π ε T) := fun i k => by
      simp only [turn, pads, Pi.add_apply, Finset.sum_apply, still δ T (.opening m) (by simp) (by simp) i k, rdOff _ i k (.opening m) (by simp),
        lateOf, reduceCtorEq, if_false, add_zero]
      rw [sum_eq_single m (fun m' _ hm => mvOff m' _ _ _ _ (by simpa using hm.symm)) (by simp)]
    rw [e.pad, move]; exact mvSpec m X.crew kD T _ j hj
  · have e : SameAt .rounding (T + rd (X.roundMove (δ true) + ε)) (turn δ π ε T) := fun i k => by
      simp only [turn, Pi.add_apply, still δ T .rounding (by simp) (by simp) i k, padsOff δ T i k .rounding (by simp), lateOf,
        reduceCtorEq, if_false, add_zero]
    rw [e.pad]; exact rdSpec X.crew kR T _ j hj
  · have e : SameAt .online (T + lateOf π) (turn δ π ε T) := fun i k => by
      simp only [turn, Pi.add_apply, still δ T .online (by simp) (by simp) i k, padsOff δ T i k .online (by simp),
        rdOff _ i k .online (by simp), add_zero]
    rw [e.pad]; exact pad_late X.crew hX.keyed T π hj
  · have back : sft (-δ) (turn δ π ε T) = T + pads δ T + rd (X.roundMove (δ true) + ε) + lateOf π := by
      simp only [sft, turn, Pi.neg_apply, lin_neg]
      funext i j u n; simp only [Pi.add_apply, Pi.neg_apply]; ring
    have home (b) : SameAt (.point b) T (sft (-δ) (turn δ π ε T)) ∧ SameAt (.deal b) T (sft (-δ) (turn δ π ε T)) := by
      rw [back]
      exact ⟨(((SameAt.refl _ _).add fun i j => padsOff δ T i j _ (by simp)).add fun i j => rdOff _ i j _ (by simp)).add
        fun i j => lateOf_off π i j (by simp), (((SameAt.refl _ _).add fun i j => padsOff δ T i j _ (by simp)).add
        fun i j => rdOff _ i j _ (by simp)).add fun i j => lateOf_off π i j (by simp)⟩
    have p : pads (-δ) (turn δ π ε T) = -pads δ T := by
      simp only [pads, ← sum_neg_distrib, ← lin_neg]
      refine sum_congr rfl fun m _ => congrArg _ (funext fun i => ?_)
      simp only [Scene.showMove, X.vals_congr (deal δ π ε T), X.vals_congr home, Pi.neg_apply, ← smul_neg]
      congr 1; funext k; simp [ofP]
    have r : X.roundMove (-δ true) + -ε = -(X.roundMove (δ true) + ε) := by
      rw [neg_add]; congr 1
      funext i; simp only [Scene.roundMove, ← cutL_apply, map_neg, smul_neg, Pi.neg_apply]
    show sft (-δ) (turn δ π ε T) + pads (-δ) (turn δ π ε T) + rd (X.roundMove (-δ true) + -ε) + lateOf (-π) = T
    rw [back, p, r, lin_neg, lateOf_neg]
    funext i j u n; simp only [Pi.add_apply, Pi.neg_apply]; ring
end MoulinHelped.Adaptive
