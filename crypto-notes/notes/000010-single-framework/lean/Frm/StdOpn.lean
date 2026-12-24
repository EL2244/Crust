import Frm.StdStep
namespace Frm.Std
open Skel Skel.Dist Comp
variable {Pt Pb In Sl X O Out HX HY : Type}
variable {Γ : Prg Pt Pb In Sl X O HX HY} {F : Alg X Pb In Out HX HY} {P : Pol Pt} {D : X → Dist X} {mk : List Pt → Pb}
  {idx : Sl → Option Nat} {d n : Nat} {uY : List HY} {sim : Sl → List Pb → In → Out → Prog HX HY (List O)} {ε : Rat} {x0 : X}
  {m : Gh Pt In Sl X O HX HY} {f : Ans Pt Pb In O HY × RS Pt Pb In Sl X O HX HY → Rat}
  {f' : Ans Pt Pb In O HY × IS Pt In Sl X O HX HY → Rat}

theorem draw_at (lw : Nat → Dist X) {g : Nat} (hg : g < n) (G : (Nat → X) → Rat) :
    (prodF lw (fun _ => x0) (List.range n)).E G =
      (lw g).E fun y => (prodF (setAt lw g (.pure y)) (fun _ => x0) (List.range n)).E G := by
  have mem := List.mem_range.2 hg
  rw [prodF_extract lw _ List.nodup_range mem x0]
  refine E_congr _ fun y => ?_
  rw [prodF_extract (setAt lw g (.pure y)) _ List.nodup_range mem x0, setAt_self, E_pure, setAt_setAt]
theorem over_at (lw : Nat → Dist X) {g : Nat} (hg : g < n) (h : (lw g).mass = 1) (G : (Nat → X) → Rat) (y : X) :
    (prodF lw (fun _ => x0) (List.range n)).E (fun e => G (setAt e g y)) =
      (prodF (setAt lw g (.pure y)) (fun _ => x0) (List.range n)).E G := by
  have mem := List.mem_range.2 hg
  rw [prodF_extract lw _ List.nodup_range mem x0, prodF_extract (setAt lw g (.pure y)) _ List.nodup_range mem x0, setAt_self,
    E_pure, setAt_setAt]
  simp only [setAt_setAt]
  rw [E_const, h]; simp

noncomputable def Gh.new (m : Gh Pt In Sl X O HX HY) (D : X → Dist X) (g : Nat) (W : List Pt) : Gh Pt In Sl X O HX HY :=
  { m with s := { m.s with ws := put m.s.ws g (some W) }, lw := setAt m.lw g (D m.k) }
theorem pubsOf_new (hs : Shape Γ idx d) (ok : Okay Γ F P D mk idx d n m) {g W} (e : m.s.ws g = none) {a : Sl}
    (c : ∀ g ∈ Γ.G a, m.cs g = true) (p : Pb) : pubsOf mk idx (put m.s.ws g (some W)) p a = pubsOf mk idx m.s.ws p a ∧ idx a ≠ some g := by
  have ne : idx a ≠ some g := fun h => by
    have := ok.cached g (c _ (by rw [hs.groups, h]; simp)); rw [e] at this; cases this
  refine ⟨?_, ne⟩
  unfold pubsOf
  cases h : idx a with
  | none => rfl
  | some g' => simp only [Option.toList, List.map]; rw [put_ne _ _ fun q => ne (h.trans (congrArg some q))]
theorem Okay.new (hs : Shape Γ idx d) (ok : Okay Γ F P D mk idx d n m) {g W} (hg : g < n) (e : m.s.ws g = none) :
    Okay Γ F P D mk idx d n (m.new D g W) := by
  have mono : ∀ g', (m.s.ws g').isSome → (put m.s.ws g (some W) g').isSome := fun g' h => by unfold put; split; rfl; exact h
  refine { ok with cached := fun g' h => mono _ (ok.cached g' h), handed := fun g' i h => mono _ (ok.handed g' i h)
                   lt := fun g' h => ?_, unset := fun g' h => ?_, law := fun g' h o => ?_, tr := fun nm l t => ?_ }
  · by_cases c : g' = g
    · exact c ▸ hg
    · exact ok.lt g' ((put_ne m.s.ws (some W) c) ▸ h)
  · have c : g' ≠ g := fun c => by subst c; cases (put_self m.s.ws g' (some W)).symm.trans h
    have := ok.unset g' ((put_ne m.s.ws (some W) c).symm.trans h)
    exact ⟨(congrArg Dist.mass (setAt_ne m.lw (D m.k) c)).trans this.1, this.2⟩
  · by_cases c : g' = g
    · subst c; exact setAt_self _ _ _
    · exact (setAt_ne m.lw (D m.k) c).trans (ok.law g' ((put_ne m.s.ws (some W) c) ▸ h) o)
  · obtain ⟨x, vs, y, a, b, c, z⟩ := ok.tr nm l t
    obtain ⟨p, ne⟩ := pubsOf_new hs ok (W := W) e (ok.bound nm x vs a).2.1 (F.pub m.k)
    exact ⟨x, vs, y, a, fun g' h => ⟨(setAt_ne m.lw (D m.k) fun (q : g' = g) => ne (h.trans (congrArg some q))).trans (b g' h).1,
      (b g' h).2⟩, c, (congrArg (fun u => ev m.τ (trace Γ nm.1 u x (two m.k y) (d - vs.length) vs)) p).trans z⟩
theorem real_new (ok : Okay Γ F P D mk idx d n m) {g W} (e : m.s.ws g = none) (es : Nat → X) (y : X) :
    (((real F.pub mk m es).1, ({ srcOf m es with slot := put (srcOf m es).slot g (some (W, y)) }, m.τ)) : RS Pt Pb In Sl X O HX HY) =
      real F.pub mk (m.new D g W) (setAt es g y) := by
  have a : cacheOf F.pub mk m es = cacheOf F.pub mk (m.new D g W) (setAt es g y) := by
    funext g'
    show (if m.cs g' then _ else _) = if m.cs g' then _ else _
    split
    · next c =>
      cases g' with
      | zero => rfl
      | succ g' =>
        have ne : g' ≠ g := fun q => by subst q; have := ok.cached _ c; rw [e] at this; cases this
        show some (mk ((m.s.ws g').getD []), es g') = some (mk ((put m.s.ws g (some W) g').getD []), setAt es g y g')
        rw [put_ne _ _ ne, setAt_ne _ _ ne]
    · rfl
  have b : put (srcOf m es).slot g (some (W, y)) = (srcOf (m.new D g W) (setAt es g y)).slot := by
    funext g'
    show put _ g _ g' = (put m.s.ws g (some W) g').map fun W => (W, setAt es g y g')
    by_cases c : g' = g
    · subst c; rw [put_self, put_self, setAt_self]; rfl
    · rw [put_ne _ _ c, put_ne _ _ c, setAt_ne _ _ c]; rfl
  unfold real; rw [a, b]; rfl

theorem step_new (hs : Shape Γ idx d) (hf : Next Γ F P D mk idx d n ε x0 f f') (ok : Okay Γ F P D mk idx d n m) (g : Nat) (W : List Pt) :
    Goal Γ F P D mk idx n uY sim ε x0 m (.inr (.inr (.inl (.new g W)))) f f' := by
  have iff : ∀ es, (g < n ∧ (srcOf m es).slot g = none) ↔ (g < n ∧ m.s.ws g = none) := fun es => by
    show (g < n ∧ (m.s.ws g).map (fun W => (W, es g)) = none) ↔ _
    cases m.s.ws g <;> simp
  by_cases c : g < n ∧ m.s.ws g = none
  · have hr : ∀ es, (rStep F.gen F.pub D mk n uY Γ P x0 (real F.pub mk m es) (.inr (.inr (.inl (.new g W))))).E f =
        (D m.k).E fun y => f (.inr (.inr (.inl (.inr true))), real F.pub mk (m.new D g W) (setAt es g y)) := fun es => by
      refine (r_src ..).trans ?_
      simp only [stdSrc]; rw [if_pos (by exact (iff es).2 c)]
      exact (E_map _ _ _).trans (E_congr _ fun y => congrArg (fun z => f (_, z)) (real_new ok c.2 es y))
    have hi : (iStep Γ F P mk idx n sim uY (idl m) (.inr (.inr (.inl (.new g W))))).E f' =
        f' (.inr (.inr (.inl (.inr true))), idl (m.new D g W)) := by
      refine (i_src ..).trans ?_
      simp only [simS]; rw [if_pos (by exact c)]; exact E_ret _ _ _ _
    unfold Goal
    rw [E_congr _ hr, hi, E_comm]
    refine Rat.le_trans (le_of_eq' ?_) (hf _ (m.new D g W) (ok.new hs c.1 c.2))
    unfold hid
    rw [draw_at (m.new D g W).lw c.1]
    show _ = (setAt m.lw g (D m.k) g).E fun y => (prodF (setAt (setAt m.lw g (D m.k)) g (.pure y)) _ _).E _
    rw [setAt_self]
    refine E_congr _ fun y => ?_
    rw [setAt_setAt]
    exact over_at m.lw c.1 (ok.unset g c.2).1 (fun es => f (_, real F.pub mk (m.new D g W) es)) y
  · refine det hf (.inr (.inr (.inl (.inr false)))) m ok rfl rfl (fun es _ => (r_src ..).trans ?_) ((i_src ..).trans ?_)
    · simp only [stdSrc]; rw [if_neg (by exact fun h => c ((iff es).1 h))]; exact E_pure _ _
    · simp only [simS]; rw [if_neg (by exact c)]; exact E_ret _ _ _ _

end Frm.Std
