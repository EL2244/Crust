import Common.Hops.Proof.ToolsHold
import MoulinUnaided.Proof.Shared.OneCountKeys
import MoulinUnaided.Proof.Shared.OneCountLines
import MoulinUnaided.Proof.Whole.Flat.KeyRareCrowd
import MoulinUnaided.Proof.Whole.Flat.KeyRareSparse
open Common Common.Hop MoulinUnaided.Whole.Committees MoulinUnaided.Whole.Committees.OneWorld MoulinUnaided.Whole.Committees.Register MoulinUnaided.Whole.DigestLayer.OnKeys MoulinUnaided.Whole.Pairwise.OnHosts MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Real
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Stay
open Classical
open Common (ofCoins Two)
open List (Sublist sublist_nil nil_sublist)
open Common (Nothing)
open Moulin.Proof.Taken
open Moulin.Proof.Taken.Grant (Among)
variable {G : Moulin.Engine.Setup} {It Pad Share Long P σ₀ Q O E α κ : Type} {R : Q → Type} {n : ℕ}
  [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]
  {st : Moulin.Engine.Party G → Moulin.Engine.Task G → List E} {nt : ℕ → Moulin.Engine.Party G → It → List E} {B : Stack G It Pad Share Long σ₀ R} {note : Q → List E}
def notes (st : Moulin.Engine.Party G → Moulin.Engine.Task G → List E) (nt : ℕ → Moulin.Engine.Party G → It → List E) : Call n B → List E
  | .pass _ y _ => y.notes st nt | _ => []
theorem noted_others (g : B.Sparing st nt note) (h : B.Faithful st nt note) {A : P → Codes G It Pad Share Long} {nb route}
    {Λ : Many n R α} {μ : PMF κ} {par ask x} (quiet : ∀ z, Grant.Asks (note · = []) (ask z)) {F : α → List E → Prop}
    (fewer : ∀ a m o, F a m → Sublist o m → F a o) {X} (hX : Grant.Noted (notes st nt) F X) :
    Grant.Noted note F ((others B A nb route Λ μ par ask x).run X) := by
  refine hX.thins _ id (fun _ => .map (.sample _)) (fun c s => .map ?_) (fun _ _ => rfl) fun _ => fewer _
  have line {l : List E} (x' y) (hy : Sublist (Call.notes st nt y) l) (p b t) : Grant.Once (Among note []) (Among note l)
      ((ofCoins (layer (A p) B nb y b)).serve (fun q t => if x' = x ∨ B.free q then (·, t) <$> Common.call (Sum.inl q) else
        (Λ.host x' q t).via fun | .inl e => e.elim | .inr z => (ask z).via fun q => Common.call (Sum.inl q)) t :
        Prog (Q ⊕ Empty) (Two R Nothing) _) := by
    have away (q t) : Grant.Asks (Among note []) ((Λ.host x' q t).via fun
        | .inl e => e.elim | .inr z => (ask z).via fun q => Common.call (Sum.inl q) : Prog (Q ⊕ Empty) (Two R Nothing) _) :=
      .via (.all (S := fun _ => True) (fun _ => trivial) _) fun
        | .inl e, _ => e.elim | .inr z, _ => (quiet z).via fun q e => .call (sublist_nil.2 e)
    refine Grant.Once.serve (g.layer h _ _ y b) (fun q t hq => .ite (fun _ => .map (.call ?_)) fun _ => ?_)
      (fun q t hq => .ite (fun c => .map (.call ?_)) fun _ => ?_) t
    · exact sublist_nil.2 hq
    · exact away q t
    · exact hq.trans hy
    · exact (away q t).once
  rcases c with ⟨x', y, off⟩ | x' | q
  · exact .ite (fun _ => .map (.map (line x' (.pass y off) (.refl _) _ _ _))) fun _ => .pure _
  · exact .map (line x' .book .slnil _ _ _)
  · exact .map (line 0 (.free q) .slnil _ _ _)
end MoulinUnaided.Whole.DigestLayer.Lines.Stay

namespace MoulinUnaided.Whole.Lines.Key
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open List (Sublist)
open Moulin.Engine (Task)
open Moulin.Proof.Tally (Tallies)
open Moulin.Proof.Taken.Grant (Noted Asks)
open MoulinUnaided.Whole.Marking.Spot (founding founded)
open Moulin.Proof.Box (X)
variable {G : Setup} {β Q : Type} {R : Q → Type} {l : Places} {last : Unit → State G → X Bool} {n : ℕ}

theorem Most.tallies {c : (x : Q) → R x → Bool} {p : Prog Q R β} {k m : ℕ} (h : Most c p k) :
    Tallies (fun x r m => m + (c x r).toNat) p m fun _ o => o ≤ m + k := by
  induction p generalizing k m with
  | ret b => exact Nat.le_add_right ..
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun r => (ih r (h r).2).mono fun _ o e => by have := (h r).1; dsimp only at e; omega
abbrev Few (n : ℕ) (_ : Unit) (o : List ℕ) : Prop := #o.toFinset ≤ n
theorem fewer (a m o) (h : Few n a m) (s : Sublist o m) : Few n a o :=
  (card_le_card fun _ e => List.mem_toFinset.2 (s.subset (List.mem_toFinset.1 e))).trans h
def Among' (s : List (ℕ × List Bytes)) (m : ℕ) (o : List ℕ) : Prop := s.length ≤ m ∧ ∀ ρ ∈ o, ρ ∈ s.map (·.1)
theorem Among'.few {s m o} (h : Among' s m o) (e : m ≤ 0 + n) : Few n () o :=
  (card_le_card fun _ e => List.mem_toFinset.2 (h.2 _ (List.mem_toFinset.1 e))).trans
    ((List.toFinset_card_le _).trans ((List.length_map _).trans_le (h.1.trans (e.trans_eq (Nat.zero_add n)))))
theorem Among'.take {s m o} (h : Among' s m o) (y) : Among' (y :: s) (m + 1) o :=
  ⟨Nat.succ_le_succ h.1, fun ρ e => List.mem_cons_of_mem _ (h.2 ρ e)⟩
theorem Among'.start {s m o} (h : Among' s m o) {j t z key} (e : Committees.Listed (G := G) s t z key) : Among' s m (founding j t ++ o) := by
  refine ⟨h.1, fun ρ c => (List.mem_append.1 c).elim (fun c => ?_) (h.2 ρ)⟩
  obtain ⟨ρ' | _ | _⟩ := t
  · obtain ⟨hj, c⟩ := List.mem_ite_nil_right.1 c
    cases List.mem_singleton.1 c
    obtain ⟨keys, q, -⟩ := e.2 j (mem_union_left _ hj)
    rw [show G.home j = ρ from (mem_filter.1 hj).2] at q
    obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 q
    simp
  all_goals cases c
theorem faithful (D pk) : (stack D last pk).Faithful founding (fun _ _ _ => []) founded := by
  refine ⟨fun q h => ?_, ⟨rfl, fun _ => ⟨rfl, fun _ => trivial⟩⟩, fun d => ?_⟩
  · unfold founded
    split
    exacts [Bool.noConfusion h, rfl]
  rcases d with _ | _ | _ | ⟨r, j, y⟩ | _ | _ | ⟨⟨⟩⟩
  all_goals exact ⟨fun _ c => c, fun _ => trivial⟩
theorem sparing (D pk) : (stack D last pk).Sparing founding (fun _ _ _ => []) founded := fun d => by
  rcases d with _ | _ | _ | ⟨r, j, y⟩ | _ | _ | ⟨⟨⟩⟩
  all_goals exact .inr ⟨.refl _, fun _ => trivial⟩
theorem ask_quiet (nb z) : Moulin.Proof.Taken.Grant.Asks (founded · = []) (ask l nb last z) := by
  rcases z with z | p | b
  · exact ⟨rfl, fun | (none, _) => fun _ => trivial | (some _, _) => trivial⟩
  · exact ⟨rfl, fun _ => trivial⟩
  · exact ⟨rfl, fun | (none, _) => fun _ => trivial | (some _, _) => trivial⟩

section
variable {k : Committees.Kit G} {A : OneWorld.Player k (world l k last)}
abbrev turned (y : (OneWorld.net k (world l k last)).Q) : List ℕ := y.2.notes founding fun _ _ _ => []
theorem noted_taken (h : ∀ i, Most took (A i) n) : Noted (Up.notes turned) (Few n) (OneWorld.taken A) := by
  refine Tallies.layer (OneWorld.taking k (world l k last)) (fun s m o => Among' s.2 m o) (fun i => (h i).tallies (m := 0))
    (fun _ => ⟨le_rfl, nofun⟩) (fun c s m o j => ?_) fun _ _ _ _ e j => j.few e
  rcases c with b | ⟨⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩, _⟩ | _ | _ | _ | _ | _
  · simp only [OneWorld.taking]
    split
    exacts [fun _ => j.take _, j]
  · simp only [OneWorld.taking]
    split_ifs with e
    exacts [fun _ => j.start e, j]
  all_goals first | exact j | exact fun _ => j
theorem noted_stay (h : ∀ i, Most took (A i) n) : Noted founded (Few n) (OneWorld.hashless A 0) :=
  DigestLayer.Lines.Stay.noted_others (sparing ∅ k.pk) (faithful ∅ k.pk) (ask_quiet k.nb) fewer <|
    noted_plain (B := OneWorld.net k (world l k last)) (up := turned)
      (fun | .free _, _ => rfl | .pass .., h | .book _, h => Bool.noConfusion h) (fun _ _ => .map (.call rfl))
      (fun _ _ _ => .map (.call (.refl _))) fewer (noted_taken h)
end

end MoulinUnaided.Whole.Lines.Key

namespace MoulinUnaided.Whole.Real.Sparse
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open List (Sublist)
open MoulinUnaided.Whole.Pairwise.KemCode (Site)
open MoulinUnaided.Whole.DigestLayer.Handed (onLine)
open Moulin.Proof.Tally (Tallies)
open Moulin.Proof.Taken.Grant (Noted Once wideNotes noted_narrow)
open MoulinUnaided.Whole.Marking.Spot (founding founded)
open MoulinUnaided.Whole.Lines.Key (Most tookOne Few Among' fewer sparing faithful ask_quiet)
open Moulin.Proof.Box (X)
variable {G : Setup} {l : Places} {last : Unit → State G → X Bool} {n : ℕ} {k : Kit G} {A : Player l k last}
abbrev lowNotes : Low l k last → List ℕ := DigestLayer.Handed.Call.notes founding (fun _ _ _ => []) 0
abbrev toldNotes : Low l k last ⊕ Public k.N → List ℕ :=
  notes founding (fun _ _ _ => []) 0
theorem noted_takenOne (h : ∀ i, Most tookOne (A i) n) : Noted (Sum.elim (Up.notes (B := net l k last)
    (onLine founding (fun _ _ _ => []) 0)) fun _ : Site => []) (Few n) ((registering l k last).run A) := by
  refine Tallies.layer (registering l k last) (fun s m o => Among' s.2 m o) (fun i => (h i).tallies (m := 0))
    (fun _ => ⟨le_rfl, nofun⟩) (fun c s m o j => ?_) fun _ _ _ _ e j => j.few e
  rcases c with (b | ⟨⟨x, _ | _ | _ | _ | _ | _ | _ | _ | _⟩, _⟩ | _ | _ | _ | _ | _) | z
  · simp only [registering, Register.registering]
    split
    exacts [fun _ => j.take _, j]
  · exact j
  all_goals try obtain rfl : x = 0 := Fin.fin_one_eq_zero x
  · simp only [registering, Register.registering]
    split_ifs with e
    exacts [fun _ => j.start e, j]
  all_goals first | exact j | exact fun _ => j
theorem asks_once (c : Low l k last ⊕ Site) : Once (fun y => Sublist (wideNotes toldNotes y) [])
    (fun y => Sublist (wideNotes toldNotes y) (Sum.elim lowNotes (fun _ : Site => []) c)) (asks l k last c) := by
  rcases c with c | _ | _
  · simp only [asks]
    split_ifs
    exacts [.inr ⟨.refl _, fun _ => trivial⟩, trivial]
  all_goals exact .inr ⟨.slnil, fun _ => trivial⟩
theorem noted_asks {A} (h : Noted (Sum.elim lowNotes fun _ : Site => []) (Few n) A) :
    Noted (wideNotes toldNotes) (Few n) ((toAsks l k last).run A) := by
  refine h.thins _ id (fun _ => ?_) (fun c t => .map ((asks_once c).via (fun _ h => .call h) fun _ h => .call h)) (fun _ _ => rfl) fewer
  refine Moulin.Proof.Taken.Grant.Asks.via (S := fun y => Sublist (wideNotes toldNotes y) []) (.bind ?_ fun _ => ⟨.slnil, fun _ => trivial⟩) fun _ h => .call h
  exact fun _ => .via (.all (S := fun _ => True) (fun _ => trivial) _) fun
    | .inl _, _ => ⟨.slnil, fun _ => trivial⟩ | .inr _, _ => ⟨.slnil, fun _ => trivial⟩
theorem noted_keyless (h : ∀ i, Most tookOne (A i) n) : Noted toldNotes (Few n) (keyless A) := by
  have e : (ahead l k last).run A = (toAsks l k last).run ((toKeys l k last).run ((registering l k last).run A)) :=
    (tools.composes ..).trans (tools.composes ..)
  unfold keyless
  rw [e]
  exact noted_narrow (fun _ => rfl) fewer (noted_asks (KemCode.noted_plain (B := net l k last)
    (up := onLine founding (fun _ _ _ => []) 0)
    (fun | .free _, _ => rfl | .pass .., h | .book _, h | .drop _, h => Bool.noConfusion h)
    (fun | (_, some _), _ => .map (.call rfl) | (_, none), _ => .pure _)
    (fun | (_, some _), _, _ => .map (.call (.refl _)) | (_, none), _, _ => .map (.call .slnil)) fewer (noted_takenOne h)))
attribute [local irreducible] Layer.run in
theorem noted_one (h : ∀ i, Most tookOne (A i) n) : Noted founded (Few n) (hashless A) :=
  noted_others (B := (family l k last).B) (sparing ∅ k.pk) (faithful ∅ k.pk)
    (ask_quiet k.nb) fewer (noted_keyless h)
end MoulinUnaided.Whole.Real.Sparse
namespace MoulinUnaided.Whole.Lines.Key
open MoulinUnaided.Whole.Marking.Spot (crowd_zero)
attribute [local irreducible] Layer.run Game.chance OneWorld.hashless Real.hashless in
theorem sparse : Sparse := fun _ _ last _ _ hi =>
  ⟨fun _ _ h => crowd_zero last hi (noted_stay h), fun _ _ h => crowd_zero last hi (Sparse.noted_one h)⟩
end MoulinUnaided.Whole.Lines.Key
