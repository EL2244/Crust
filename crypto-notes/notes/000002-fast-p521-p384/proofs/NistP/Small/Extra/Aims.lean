import NistP.Small.Extra.Loops
/-! # The aims of turns, without the list of all words where the status is the only result, and in groups of paths -/
namespace NistP.Small.Extra
open Isa (W Fn Calls)
open NistP.Word Isa.Word NistP.Edge NistP.Edge.Sym Text Across
open NistP.SmallBase.Trace Expect
open NistP.SmallBase.Words.Modulus (Gives)

def stageAims (out more : ℕ) (l : List Lay) (late : BT) (π : List Bool) (outs : List Node) : List Aim :=
  let t := π.length
  let j := ((late.along true π).map (·.2.length - 1)).getD 0
  [⟨some (outs.take t), [(0, fun _ => .full)], fun c s => Nat.blt t outs.length && c.gives (outs.take t) (testsWant t) (fun _ _ => false) (late.along false π) s⟩,
   ⟨none, [(0, fun _ => .full)], fun c s => stays out more l (outs.drop t) && c.gives (bif j == 0 then [outs.getLastD (.c 0)] else results t outs) (byteWant j) (fun _ _ => false) (late.along true π) s⟩]

theorem stageAims_eq (out more l late) : stageAims out more l late = turnAims out more l late := by
  funext π outs
  simp only [stageAims, turnAims]
  generalize ((late.along true π).map (·.2.length - 1)).getD 0 = j
  cases j <;> rfl

variable [rt : Routines] {C : Curve} {D : Dump} {X : Format C.p}

/-- If the checks pass on groups of paths that cover all, the caller that lays the words answers as the tree says. -/
theorem turn_grouped {R : C.S} {P T aids jobs lanes le r A} {K : Key} {means inl laws known late} {E : Trees} {given runs n more lays} {u : Sum} {groups : List (List (List Bool))} (hl : le = X.le)
    (hb : ∀ F, Gives F T → Text.Part F T.length aids → ∀ e ∈ lanes, Small.Means (Seam.flat X D.form.limbs) (ideal C R) (F.fn e.1) e.2.1 e.2.2)
    (U : Units P T jobs) (hr : T.length + aids.length = r) (wf : wfTable 0 (T ++ aids.map some) = true) (L : Lawful (T ++ aids.map some) lanes means inl laws)
    (S : Stocked (K.consts false) A known) (e : E.bt A false = late) (h : ready D P K runs r = true)
    (all : late.paths.all groups.flatten.contains = true)
    (c : ∀ l ∈ groups, Covered inl P rules (taken true (jobs.map (·.sum) ++ outsides D runs r)) u l (context A le means laws (keyed (infos D runs r)) known) given (stageAims n more lays late))
    {ι} {Q : List (List ℕ) → Prop} (H : ∀ ι', (∀ i < rawBase, ι' i = ι i) → ∃ out, (E.tree false (real C.p (ideal C R) ι')).Holds (ideal C R) out ∧ Q out)
    {Y f J control} (O : Obeying runs Y C D R X f J control) {m args v} (ld : P.Loaded m) (I : Sym.Ins m u.objs u.params args v)
    (pw : (u.params.zip args).Pairwise (PairOk u)) (giv : ∀ g ∈ given, g.Holds (Seam.flat X D.form.limbs) ι v) :
    ∃ o out j, Edge.Call P Y u.name args m (u.Gives m args o) ∧ Shows X (o.getLastD 0 :: o.dropLast) (byteWant j) out ∧ Q out ∧
      ∃ σ : ℕ → W, (∀ i < v.length, σ i = v.getD i 0) ∧ (o.drop n).take (curveWords + more) = (overlaid n more lays).map (·.eval σ) := by
  simp only [ready, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨fr, k⟩, low⟩ := h
  subst k e
  rw [← D.consts_key] at S
  obtain ⟨F, t, G', GT, GA, hs, op⟩ := world hr.symm U wf fr O
  have V := L.valid (X := Seam.flat X D.form.limbs) (runs := keyed (infos D runs _)) S rfl hl G' (hb F GT GA) fun g r e => by
    have m := keyed_mem e
    obtain ⟨hi, ev⟩ := op _ m
    obtain ⟨q, -, e⟩ := List.mem_map.1 m
    have lo := List.all_eq_true.1 low _ hi
    obtain ⟨-, rfl⟩ := Prod.mk.inj e
    exact ⟨rfl, rfl, by simp only [lowRun, Bool.and_eq_true, decide_eq_true_eq] at lo; exact lo.2, fun x => ⟨_, computes_flat lo ((O.1 _ hi).1.2 x).1, ((O.1 _ hi).1.2 x).2, ev x⟩⟩
  obtain ⟨o, out, j, a, b, z⟩ := turn_ways t (fun u hu => hs u (List.mem_filter.1 hu).1) (fun π hπ => by
    obtain ⟨l, hl, hπ⟩ := List.mem_flatten.1 (List.contains_iff_mem.1 (List.all_eq_true.1 all π hπ))
    obtain ⟨extra, mo, c⟩ := c l hl
    exact ⟨_, V.also (L.inlines G') mo, stageAims_eq .. ▸ c π hπ⟩) H ld I pw giv
  exact ⟨o, out, j, a, (shows_flat (by simp [byteWant, lowArg])).1 b, z⟩

end NistP.Small.Extra
