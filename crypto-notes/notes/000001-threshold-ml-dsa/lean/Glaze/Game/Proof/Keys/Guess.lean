import Glaze.Game.Proof.Keys.Pairs
import MoulinUnaided.Proof.EngineWire.WholeHost
/-! # The game after the write, as a program that names pair keys -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Channels Function Classical
open Finset hiding image
open Moulin.Engine (Setup Face After Crs Piece Top)
open OnWire (limits desk)
open MoulinUnaided (EngineWire.Move EngineWire.Small EngineWire.Whole)
open MoulinUnaided.EngineWire (Suite Wider Input PadInput Pad Handle Asking Lines lines atop constants)
open MoulinUnaided.Joined (serve_calls via_calls)
open scoped ENNReal

namespace Guess
section
variable {Q α β σ : Type} {R : Q → Type} {ok : Q → Prop}
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (a : Only ok p) (b : ∀ x, Only ok (f x)) : Only ok (p >>= f) := by
  induction p with
  | ret x => exact b x
  | draw l k ih => exact fun x => ih x (a x)
  | ask x k ih => exact ⟨a.1, fun r => ih r (a.2 r)⟩
theorem map {p : Prog Q R α} {f : α → β} (a : Only ok p) : Only ok (f <$> p) := bind a fun _ => trivial
theorem mapM {ι : Type} {f : ι → Prog Q R α} (a : ∀ i, Only ok (f i)) : ∀ l : List ι, Only ok (l.mapM f)
  | [] => trivial
  | i :: l => by rw [List.mapM_cons]; exact bind (a i) fun _ => bind (mapM a l) fun _ => trivial
theorem keeps_inv {h : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop} (hh : ∀ x, ok x → ∀ s, Inv s → ∀ r ∈ (h x s).support, Inv r.2)
    {p : Prog Q R α} (a : Only ok p) {s} (hs : Inv s) : ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p generalizing s with
  | ret x => intro r hr; rwa [mem_lawWith_pure.1 hr]
  | draw l k ih => intro r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (a b) hs r hb
  | ask x k ih => intro r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ (a.2 _) (hh x a.1 s hs y hy) r hb
end
end Guess

variable {G : Setup} {α β : Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] {Ψ : Wider Φ} (Ξ : Widest Ψ)
  (p : Fin G.n → Fin G.n → B32) (A : Caller F Φ α) (ρ : Moulin.Engine.Rules G) (K : After F α)
abbrev Tops (F : Face G) (Φ : Suite G) : (Top F ⊕ Peers G × ((Input G Piece Piece ⊕ PadInput G) ⊕ VeilInput G)) ⊕ Ora₆ G → Type :=
  Two (Two (Top.Reply F) fun _ => ((Φ.Tag × Moulin.Engine.Dealt) × Pad) × Veil) (Ora₆.Ans F Φ)
def raise (l : Lines F Φ β) : Prog _ (Tops F Φ) β := l.via fun
  | .inl z => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inl (.inr (y.1.2, .inl y.2))) fun r => .ret r.1
/-- The network, with the later game left open. -/
def openNet (Ψ : Wider Φ) (s : Crs G) : (x : (EngineWire.Move F Φ ⊕ EngineWire.Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G) → EngineWire.Whole Φ →
    Prog _ (Tops F Φ) (Two (Asking F Φ) (Two (Ora₆.Ans F Φ) fun _ => Veil) x × EngineWire.Whole Φ)
  | .inl x, w => raise (lines Ψ ρ limits s x w)
  | .inr (.inl z), w => .ask (.inr z) fun r => .ret (r, w)
  | .inr (.inr y), w => .ask (.inl (.inr (y.1, .inr y.2))) fun r => .ret (r.2, w)
def high := under (under (under (ro K.ν) K.around) (underKeys (H := Peers G) Ξ.F)) (keeps (V' := Ora₆.Ans F Φ) Ora₆.law)
theorem apart_left (q : Prog K.Z K.V β) (T U e) : lawWith (apart Ξ K) (q.via fun z => .ask (.inl (.inl z)) .ret) (T, U, e) =
    (lawWith (ro K.ν) q e).map fun r => (r.1, T, U, r.2) := by
  rw [lawWith_via, ← lawWith_abs (h := ro K.ν) (fun e => (T, U, e)) fun x e => ?_]
  exact (lawWith_call (apart Ξ K) (.inl (.inl x)) (T, U, e)).symm
theorem high_left (y T t) : high Ξ K (.inl y) (T, t) =
    (under (under (ro K.ν) K.around) (underKeys (H := Peers G) Ξ.F) y t).map fun r => (r.1, T, r.2) := under_left ..
theorem high_right (z T t) : high Ξ K (.inr z) (T, t) = (ro Ora₆.law z T).map fun r => (r.1, r.2, t) := under_right ..
theorem high_top (z T U k e) : high Ξ K (.inl (.inl z)) (T, U, k, e) =
    (lawWith (ro K.ν) (K.around z k) e).map fun r => (r.1.1, T, U, r.1.2, r.2) := by
  rw [high_left]; simp only [under, underKeys, lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem high_stream (x T U k e) : high Ξ K (.inl (.inr x)) (T, U, k, e) =
    (apart Ξ K (.inl (.inr x)) (T, U, e)).map fun r => (r.1, r.2.1, r.2.2.1, k, r.2.2.2) := by
  rw [high_left]
  simp only [under, underKeys, lawWith_map, Suite.lookup, apart]
  cases c : U x.1 with
  | some v => rw [ro_some _ c]; simp only [lawWith_pure, PMF.pure_map]
  | none => rw [ro_none _ c]; simp only [lawWith_map, lawWith_sample, PMF.map_comp]; rfl
theorem high_raise (l : Lines F Φ β) (T U k e) : lawWith (high Ξ K) (raise l) (T, U, k, e) =
    (lawWith (apart Ξ K) ((l.serve (atop K) k).via fun
      | .inl z => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inl (.inr (y.1.2, .inl y.2))) fun r => .ret r.1) (T, U, e)).map
      fun r => (r.1.1, r.2.1, r.2.2.1, r.1.2, r.2.2.2) := by
  induction l generalizing T U k e with
  | ret a => symm; exact PMF.pure_map _ ((a, k), T, U, e)
  | draw μ f ih => exact (congrArg μ.bind (funext fun b => ih b ..)).trans (PMF.map_bind ..).symm
  | ask x f ih =>
    rcases x with z | y
    · show PMF.bind (high Ξ K (.inl (.inl z)) _) _ = PMF.map _ (lawWith _ (Prog.via _ (atop K (.inl z) k >>= _)) _)
      rw [via_bind, lawWith_seq, atop, via_via]
      erw [apart_left, high_top]
      rw [PMF.bind_map, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih ..)
    · show PMF.bind (high Ξ K (.inl (.inr (y.1.2, .inl y.2))) _) _ = PMF.map _ (PMF.bind (apart Ξ K (.inl (.inr (y.1.2, .inl y.2))) _) _)
      rw [high_stream, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => ih ..)
theorem mean_over (s : Crs G) (q : Upper F Φ β) (w k T U e) (φ : Table F Φ → ℝ≥0∞) :
    mean (lawWith (apart Ξ K) (q.serve (below ρ K Ψ s) (w, k)) (T, U, e)) (fun r => φ r.2.1) =
      mean (lawWith (under (high Ξ K) (openNet ρ Ψ s)) q (w, T, U, k, e)) fun r => φ r.2.2.1 := by
  rw [mean_lawWith_serve, ← lawWith_abs (h := under (apart Ξ K) (below ρ K Ψ s)) (fun t => (t.1.1, t.2.1, t.2.2.1, t.1.2, t.2.2.2)) ?_ q
    ((w, k), T, U, e), mean_map]
  rintro (x | z | y) ⟨⟨w, k⟩, T, U, e⟩
  · simp only [under, below, openNet, high_raise, lawWith_map, PMF.map_comp]; rfl
  · simp only [under, below, openNet, lawWith]
    rw [high_right]
    simp only [apart, PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
  · simp only [under, below, openNet, lawWith]
    erw [high_stream]
    simp only [PMF.bind_map, PMF.map_bind, PMF.pure_map, comp_def]
/-- The strings at which the table holds a channel key. -/
def asked (T : Table F Φ) : Set B32 := {key | T (.pair key) ≠ none}
def OwnKeys : (EngineWire.Move F Φ ⊕ EngineWire.Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G → Prop
  | .inr (.inl (.pair key)) => ∃ i j, key = p i j | _ => True
theorem only_layer (x) (b : Notes F) : Only (OwnKeys p) (layer Ξ p (.inl x) b) := by
  have ps (y : EngineWire.Move F Φ) : Only (OwnKeys p) (pass y) := ⟨trivial, fun _ => trivial⟩
  have pr (i j) : Only (OwnKeys p) (ora (F := F) (Φ := Φ) (.pair (p i j))) := ⟨⟨i, j, rfl⟩, fun _ => trivial⟩
  rcases x with x | x
  swap; · exact ⟨trivial, fun _ => trivial⟩
  cases x with
  | key => trivial
  | start j t =>
    simp only [layer]
    split
    · exact Guess.bind (Guess.mapM (fun c => Guess.bind (pr j c) fun k => ps (.key _ j c k)) _) fun _ => Guess.map (ps _)
    · trivial
  | reply c r held sum tags =>
    simp only [layer]
    split
    · refine Guess.bind (ps _) fun m => ?_
      split
      · refine Guess.bind (Guess.map (Guess.mapM (fun j => Guess.map ?_) _)) fun _ => trivial
        by_cases c : j ∈ G.C
        · rw [if_pos c]; exact Guess.map (pr ..)
        · rw [if_neg c]; exact ⟨trivial, fun _ => trivial⟩
      · trivial
    · trivial
  | pass c v tags =>
    simp only [layer]
    split
    exacts [Guess.bind ⟨trivial, fun _ => trivial⟩ fun _ => Guess.map (ps _), trivial]
  | _ => exact Guess.map (ps _)
theorem over_step (s : Crs G) (x t) : ∀ r ∈ (under (high Ξ K) (openNet ρ Ψ s) x t).support,
    asked r.2.2.1 ⊆ asked t.2.1 ∪ {key | x = .inr (.inl (.pair key))} := by
  obtain ⟨w, T, U, k, e⟩ := t
  have still (y) (t) (h : t.1 = T) : ∀ r ∈ (high Ξ K (.inl y) t).support, r.2.1 = T := by
    obtain ⟨_, U, k, e⟩ := t
    intro r hr
    rw [high_left] at hr
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact h
  intro r hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | z | x
  · have := Guess.keeps_inv (ok := fun y => y.isLeft = true) (h := high Ξ K) (Inv := fun t => t.1 = T) (p := raise (lines Ψ ρ limits s x w))
      (by rintro (y | _) o; exacts [still y, nomatch o]) (by
        unfold raise; generalize lines Ψ ρ limits s x w = l
        induction l with
        | ret => trivial
        | draw _ _ ih => exact ih
        | ask y _ ih => cases y <;> exact ⟨rfl, fun _ => ih _⟩) rfl y hy
    exact fun key m => .inl (this ▸ m)
  · obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    rw [high_right] at hu
    obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hu
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    intro key m
    by_cases c : Ora₆.pair key = z
    · exact .inr (c ▸ rfl)
    · exact .inl fun n => m ((congrFun (mem_ro _ hv).1 _).trans ((update_of_ne c ..).trans n))
  · obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hy
    exact fun key m => .inl (still _ _ rfl u hu ▸ m)
/-- The table holds few channel keys. -/
theorem asked_few (s : Crs G) {h h' : ℕ} {x} (calls : (A x).Calls Sum.isRight h) (w T U k e) (few : (asked T).encard ≤ h') :
    ∀ r ∈ (lawWith (under (high Ξ K) (openNet ρ Ψ s)) (layered Ξ p A x) (w, T, U, k, e)).support, (asked r.2.2.1).encard ≤ (h + h' + G.n ^ 2 : ℕ) := by
  intro r hr
  obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
  rw [lawWith_serve] at hy
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
  let own : Set B32 := Set.range (uncurry p)
  have := lawWith_grows (μ := fun t => (asked t.2.2.1 \ own).encard) (k := 1) (h := under (under (high Ξ K) (openNet ρ Ψ s)) (layer Ξ p))
    (fun x t r hr => ?_) calls.law _ z hz
  · refine (Set.encard_le_encard (show _ ⊆ (asked z.2.2.2.1 \ own) ∪ own from fun a m => by by_cases a ∈ own <;> simp [*])).trans
      ((Set.encard_union_le ..).trans ?_)
    push_cast at this ⊢
    refine add_le_add (this.trans ?_) ((Set.image_univ ▸ Set.encard_image_le _ _).trans (by simp [Set.encard_univ, sq]))
    rw [one_mul, add_comm]
    exact add_le_add_right ((Set.encard_le_encard Set.diff_subset).trans few) _
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases x with x | z
  · refine le_self_add.trans' (Set.encard_le_encard (Guess.keeps_inv (Inv := fun u => asked u.2.1 \ own ⊆ asked t.2.2.1 \ own)
      (fun c o u i v hv a m => i ⟨(over_step Ξ ρ K s c u v hv m.1).resolve_right ?_, m.2⟩) (only_layer Ξ p x t.1) subset_rfl y hy))
    rintro rfl
    obtain ⟨i, j, rfl⟩ := o
    exact m.2 ⟨(i, j), rfl⟩
  · obtain ⟨u, hu, rfl⟩ := mem_lawWith_map.1 hy
    rw [ora] at hu
    erw [lawWith_call] at hu
    refine (Set.encard_le_encard (show _ ⊆ (asked t.2.2.1 \ own) ∪ {key | z = .pair key} from fun a m =>
      (over_step Ξ ρ K s _ _ u hu m.1).imp (⟨·, m.2⟩) fun c => Sum.inl.inj (Sum.inr.inj c))).trans ((Set.encard_union_le ..).trans (add_le_add_right ?_ _))
    exact Set.encard_le_one_iff.2 fun a b ha hb => Ora₆.pair.inj (ha.symm.trans hb)

end Glaze.Game.OnKeys
