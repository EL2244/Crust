import Ogive.Proof.Three.Keys
/-! # Keys: the step -/
noncomputable section
namespace Ogive.Three.Proof.KeysStep
open Classical Finset Function Common Common.Hop Three.Front CoreTie BareStep HalvesStep
variable {Γ : Setting} {g : Table Γ} {A : Mat} {x₀ : Option Pair} {β : Books Γ} {e : Extra Γ} {w : Written Γ} {T : Tab (Cell.Ans (Γ := Γ))}
variable {i : Γ.Party} {d pb : Hash} {key : (Γ.Party → Pair) × Vec 6 Fq} {l : Listed (Ask .three Γ)} {P : Pool Γ} {x : Attempt} {pk : Pick}
  {c : Told Γ × ℕ × Hash} {told : Counts Γ}

theorem gave_keeps (new : β.gave (i, d) = none) {y z y'} (h : β.gave y = some z) : update β.gave (i, d) y' y = some z := by
  rw [update_of_ne fun e => by rw [e, new] at h; cases h]; exact h
theorem quiet_lastKeys {lb κ} : Only (¬ Loud ·) (low .late A w (lastKeys β P d lb κ)) := quiet_low (only_lastKeys fun _ => .inl rfl)
theorem quiet_mask {a} : Only (¬ Loud ·) (readMask w i pb a) := only_via (U := SoftPub) (only_H trivial) fun _ => HalvesStep.only_pub
theorem lastKeys_eq (me : P.S P.p ≠ Γ.u) (last : LastOn e d P c.2.2) (κ : Fin 3 → Key) :
    Hop.eval g (low .late A w (lastKeys β P d c.2.2 (update κ P.p 0))) = fun q => shaped g A w β e P d c.2.2 q (κ q) := by
  funext q
  simp only [eval_low, lastKeys, eval_each, eval_ite, eval_map, eval_pure, shaped, last, and_true]
  by_cases a : q = P.p
  · subst a; simp [me]
  · simp [a]
theorem only_allSeals : Only (fun z => ∃ q q', z = sealCell (P.S q) (P.S q') c.2.2) (low .late A w (allSeals P c)) := by
  simp only [allSeals, low, via_each]
  exact only_each fun q => by
    have := low_sealOf (A := A) (w := w) (S := P.S) (l := q) (lb := c.2.2)
    rw [low] at this; rw [this]
    exact only_bind (only_call ⟨_, _, rfl⟩) fun _ => only_map _ (only_call ⟨_, _, rfl⟩)
theorem send_keys (k : Calls halved β e i d key l P x pk pb c) (h : Covered g A β e w T) :
    Le (lazyT (Cell.law true) ((under .late A w (sends halved A x₀ β e i d key.1 l P x pk told pb c)).via (fixOff Loud g)) T)
      (fixed g (under .late A w (sends keyed A x₀ β e i d key.1 l P x pk told pb c))) fun y y' =>
        y.1 = y' ∧ (Kept β w y.1.2 → Covered g A y.1.1.2 (afterGave e i d c) y.1.2 y.2) := by
  have me : P.S P.p ≠ Γ.u := k.own ▸ k.honest
  rw [sends_halved, sends_keyed, Common.via_bind, lazyT_bind, fixed_bind, fixed_sample, unif_swap]
  refine (keys_le k h rfl).bind ?_
  rintro ⟨keys, T₁⟩ κ ⟨hk, gr, val⟩
  dsimp only at hk gr val ⊢
  by_cases last : LastOn e d P c.2.2
  swap
  · obtain rfl : keys = update κ P.p 0 := hk.trans (funext fun q => by by_cases a : q = P.p <;> simp [shaped, a, last])
    simp only [if_neg last, Common.via_map, via_sample, lazyT_map, lazyT_sample, PMF.map_comp, fixed_pure]
    exact Le.map ((Le.same (unif Resp)).mono fun z _ a => a.1 ▸ ⟨rfl, fun kp => h.after k rfl rfl rfl (fun _ => id) (touched_keys k gr) val kp⟩)
  simp only [if_pos last]
  refine Le.right fun z _ => ?_
  rw [fixed_quiet quiet_lastKeys.noDraw, lastKeys_eq me last, ← hk, fixed_quiet (quiet_low (soft_seals k.seated)).noDraw, fixed_bind, Common.via_bind, lazyT_bind]
  have new : T₁ (.bld P.S l.pid c.2.2) = none := Option.not_isSome_iff_eq_none.1 fun s => by
    rcases gr.2 _ s with s | ⟨s, t⟩
    · obtain ⟨j, d', c', a₁, a₂, a₃⟩ := h.masks _ _ _ s
      obtain ⟨rfl, -, -, -, a₄, -⟩ := k.other rfl a₁ a₂
      simp [a₄] at a₃
    · rcases t s with ⟨_, a⟩ | ⟨_, _, a⟩ <;> cases a
  refine (halves_le k.seated new).bind ?_
  rintro ⟨m, T₂⟩ _ ⟨rfl, gr₂⟩
  dsimp only at gr₂ ⊢
  set sealed := Hop.eval g (low .late A w (seals (noteGave β i d ⟨c.2.1, told, pb, z, keys⟩) P l.pid d c.2.2)) with hs
  rw [Common.via_bind, lazyT_bind, ← PMF.pure_bind sealed fun s => fixed g (_ <$> readMask w i pb (s P.p))]
  refine (le_path (b := sealed) (R := fun r s => s = sealed ∧ (∀ q, P.S q ≠ Γ.u → r.1 q = s q) ∧
    Grown Loud (fun z => ∃ q q', z = sealCell (P.S q) (P.S q') c.2.2) T₂ r.2) only_allSeals fun r g₃ ev => ⟨rfl, fun q hq => ?_, g₃⟩).bind ?_
  · have ov := over_fill (g := g) (g₃.pure (gr₂.pure (gr.pure h.pure)))
    have o₁ := (ov.back g₃.1).back gr₂.1
    rw [← ev _ ov, hs, ← seal_eq k.seated hq ov.2 fun q' ne hq' => ?_]
    · simp only [allSeals, eval_low, eval_each]
    · by_cases a : q' = P.p
      · subst a; rw [val _ o₁, k.own]; simp only [noteGave, update_self]; rfl
      · obtain ⟨y, hy, vl⟩ := keys_of k h rfl last a hq'
        rw [← vl _ (o₁.back gr.1), show (noteGave β i d _).gave (P.S q', d) = some y from gave_keeps k.new hy]; rfl
  rintro ⟨s, T₃⟩ _ ⟨rfl, same, g₃⟩
  dsimp only at same g₃ ⊢
  have rm {a} : readMask (put w (unmasked β P d sealed m)) i pb a = readMask w i pb a := k.own ▸ readMask_put k.seated
  rw [ending, lazyT_off (only_map _ quiet_mask).within, same _ me, unmasked_congr same, rm, fixed_map, fixed_map]
  refine Le.mapLeft (Le.map ((Le.same _).mono ?_))
  rintro v _ ⟨rfl, -⟩
  refine ⟨by rw [final', final', unsealed_congr same], fun kp => h.after k rfl rfl rfl (fun y a => ?_) ((touched_keys k gr).trans ((gr₂.mono ?_).trans (g₃.mono ?_)))
    (fun g' o => val g' ((o.back g₃.1).back gr₂.1)) kp⟩
  · simp only [final', unsealed]; split_ifs; exacts [rfl, a]
  · rintro _ - rfl
    refine .inr (.inr ⟨_, _, rfl, ?_⟩)
    simp only [final', unsealed]; rw [dif_pos ⟨⟨trivial, k.honest⟩, P.p, k.own⟩]; rfl
  · rintro _ a ⟨q, q', rfl⟩
    refine .inl ⟨_, _, rfl, ?_⟩
    by_cases b : q' = P.p
    · rw [b, k.own]; exact update_self ..
    · exact lbs_old k rfl (k.last rfl last b a.2).1
end KeysStep
open KeysStep HalvesStep in
theorem keys (mix : Mixes) (td : Tidies) (stl : Settles) : Keys :=
  hop_label mix td stl ⟨rfl, rfl, rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl rfl (by decide) Loud (fun _ _ h => h) (fun g A _ => Covered g A)
    (fun _ _ _ _ => ⟨fun _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ h => (nomatch h), fun _ _ _ _ _ _ h => nomatch h⟩)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ f k h => h.frame f k) fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ k h => ⟨by
      rw [sends_keyed]
      exact within_bind (within_sample _) fun _ => within_ite (fun _ => within_bind quiet_lastKeys.within fun _ => within_bind (quiet_low (soft_seals k.seated)).within
        fun _ => within_bind quiet_summed fun _ => within_map _ quiet_mask.within) fun _ => trivial, send_keys k h⟩
end Ogive.Three.Proof
