import SeedEngine.Specified.Proof.HopsEndsHigh
/-! The plain world of code behind the layer is a world of the run over basic calls. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
set_option linter.unusedSectionVars false

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {α β σ : Type}
variable {X : G.Profile} {I : Intake G} {C : Finset G.Sets} {F : S.short.Fn} {k : HopsCode S σ} {fx : σ → σ} {st : Staging G σ}

/-- The layer for strings hands private replies on, and makes one call of the class of the call that it got. -/
theorem hopsEnds_intake {o : G.Call → Bool} (h₁ : ∀ i n p y, o (.aside i n p y) = false)
    (h₂ : ∀ i n e e' y, o (.reply i n e y) = o (.reply i n e' y)) (c : G.Call) (d : G.Desk) :
    (intake X I c d).Calls o (o c).toNat := by
  cases c with
  | reply i n e entry =>
    simp only [intake, desk]
    refine Prog.Calls.bind_le (a := 0) (b := (o (.reply i n e entry)).toNat) ?_ (fun _ => .map ?_) (Nat.zero_add _).le
    · generalize ((d.runs i n).elim [] fun y => I.split y.1 i y.2.1 e) = l
      induction l with
      | nil => trivial
      | cons y l ih => exact Prog.Calls.bind (a := 0) (b := 0) (.call_zero (h₁ ..) 0) fun _ => ih
    · rw [h₂ i n e]; exact .call _
  | _ => exact .map (.call _)

/-- The call names streams. -/
def hopsEndsFix : G.Call → Bool
  | .fix _ => true
  | _ => false

theorem hopsEnds_low_run (g : S.long.Streams) {p : Prog G.Call (Call.Ans G) α} (hp : p.Calls hopsEndsFix 0) (s : σ)
    (o : Option S.long.Named) :
    (p.via fun c => call (R := ClockAns S) (.inl (.run c))).serve (hopsTimed C k fx st g) (s, o) =
      (fun r => (r.1, r.2, o)) <$> (p.serve k s).via (hopsDown C g o) := by
  induction p using Prog.induction_do generalizing s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, bind_map_left, via_bind, via_sample, map_bind, ih _ (hp _)]
  | hc c f ih =>
    have e : hopsTimed C k fx st g (.inl (.run c)) (s, o) = (fun r => (r.1, r.2, o)) <$> (k c s).via (hopsDown C g o) := by
      cases c with
      | fix t => exact absurd hp.1 (by simp [hopsEndsFix])
      | _ => rfl
    have h₂ (a) : (f a).Calls hopsEndsFix 0 := Prog.Calls.mono (hp.2 a) (Nat.zero_sub _).le
    simp only [serve_seq, serve_call, bind_map_left, via_bind, via_call, map_bind, e, ih _ (h₂ _)]

theorem hopsEnds_low_hash (hk : ∀ z s, k (.hash z) s = (·, s) <$> call (R := HopsAns S) (.inl z)) (g : S.long.Streams)
    (p : Prog G.Hash (Hash.Ans G) α) (t : σ × Option S.long.Named) :
    (p.via fun z => call (R := ClockAns S) (.inl (.run (.hash z)))).serve (hopsTimed C k fx st g) t = (·, t) <$> p := by
  rw [serve_via]
  have e (z : G.Hash) (t : σ × Option S.long.Named) :
      (call (R := ClockAns S) (.inl (.run (.hash z)))).serve (hopsTimed C k fx st g) t = (·, t) <$> call z := by
    simp only [serve_call, hopsTimed, hopsLow, hk, via_map, via_call, hopsDown, Functor.map_map]
  simp only [e, serve_still, via_self]

variable (F) in
/-- The tables of streams that the layer names. -/
def hopsEndsNamed (n : S.short.Named × Y.Book) : S.long.Named := fun _ => .inr fun l => S.lengthened n.2 l (n.1.at F l)

theorem hopsDrop_true (z : G.Hash) (a : Hash.Ans G z) : hopsDrop (fun _ => True) z a = a := by
  cases z <;> simp [hopsDrop]

theorem hopsEnds_code_below (g : S.long.Streams) (d) (p : HopsProg S α) (t : HopsShelf S) :
    (p.via fun q => call (R := HopsCore.Ans) (HopsCore.code q)).serve (hopsBelow C F false (fun _ => True) g d) t =
      (·, t) <$> p.via (hopsDown C g (t.2.map (hopsEndsNamed F))) := by
  rw [serve_via]
  have e (q : HopsQuery G) (t : HopsShelf S) : (call (R := HopsCore.Ans) (HopsCore.code q)).serve
      (hopsBelow C F false (fun _ => True) g d) t = (·, t) <$> hopsDown C g (t.2.map (hopsEndsNamed F)) q := by
    rw [serve_call]
    rcases q with z | u
    · simp only [hopsBelow, hopsDown, hopsDrop_true]
    · obtain ⟨sh, _ | n⟩ := t <;> rfl
  simp only [e]
  exact hopsEnds_steady (fun (t : HopsShelf S) q => hopsDown C g (t.2.map (hopsEndsNamed F)) q) p t

variable (F) in
/-- The states of the layer and of the plain world. -/
def hopsEndsAbs (u : (G.Desk × σ) × HopsShelf S) : (G.Desk × Shelf Y × Option S.short.Named) × σ × Option S.long.Named :=
  ((u.1.1, u.2.1, u.2.2.map Prod.fst), u.1.2, u.2.2.map (hopsEndsNamed F))

theorem hopsEnds_low_step (hk : ∀ z s, k (.hash z) s = (·, s) <$> call (R := HopsAns S) (.inl z)) (g : S.long.Streams) (d)
    (c : S.Act) (u : (G.Desk × σ) × HopsShelf S) :
    (fun r => (r.1.1, hopsEndsAbs F (r.1.2, r.2))) <$> (hopsFront X I k fx st c u.1).serve (hopsBelow C F false (fun _ => True) g d) u.2 =
      (fun r => (r.1.1, r.1.2, r.2)) <$> (hopsLayer X I C F d c (hopsEndsAbs F u).1).serve (hopsTimed C k fx st g) (hopsEndsAbs F u).2 := by
  obtain ⟨⟨e, s⟩, sh, o⟩ := u
  have go (c : G.Call) (hc : hopsEndsFix c = false) : (fun r => (r.1.1, hopsEndsAbs F (r.1.2, r.2))) <$>
      ((fun r => (r.1.1, r.1.2, r.2)) <$> ((intake X I c e).serve k s).via fun q => call (R := HopsCore.Ans) (HopsCore.code q)).serve
        (hopsBelow C F false (fun _ => True) g d) (sh, o) =
      (fun r => (r.1.1, r.1.2, r.2)) <$> ((fun r => (r.1, r.2, sh, o.map Prod.fst)) <$>
        (intake X I c e).via fun c => call (R := ClockAns S) (.inl (.run c))).serve (hopsTimed C k fx st g)
          (s, o.map (hopsEndsNamed F)) := by
    have n : (intake X I c e).Calls hopsEndsFix 0 := by
      have := hopsEnds_intake (X := X) (I := I) (o := hopsEndsFix) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) c e
      rwa [hc] at this
    rw [serve_map, serve_map, hopsEnds_code_below, hopsEnds_low_run g n]
    simp only [Functor.map_map, hopsEndsAbs]
  rcases c with c | ⟨i, z⟩ | n | ⟨a, x⟩ | z | ⟨i, n, u⟩
  · cases c with
    | fix t => rfl
    | draw i => rfl
    | hash z =>
      simp only [hopsFront, hopsLayer, serve_map, serve_call, hopsEnds_low_hash hk, hopsBelow, Functor.map_map, hopsEndsAbs]
    | _ => exact go _ rfl
  · exact go _ rfl
  · cases o <;> rfl
  · simp only [hopsFront, hopsLayer, serve_map, serve_call, hopsBelow, hopsEndsAbs, map_pure]
    split_ifs with h
    · simp only [serve_map, serve_call, hopsTimed, hopsLow, if_pos h, map_pure, Option.getD_some]
      exact congrArg (fun v => pure (v, _)) (if_pos h)
    · exact congrArg (fun v => pure (v, _)) (if_neg h)
  · simp only [hopsFront, hopsLayer, serve_map, serve_call, hopsEnds_low_hash hk, hopsBelow, Functor.map_map, hopsEndsAbs]
  · have e := clocked_serve (S := S) (o := st s i n) (i := i)
      (hopsEnds_code_below (C := C) (F := F) g d (call (R := HopsAns S) (.inr u)) (sh, o))
    rw [via_call, via_call] at e
    simp only [hopsFront, hopsLayer, serve_map, serve_call, hopsTimed, e, Functor.map_map, hopsEndsAbs]

theorem hopsLow_outer (hk : ∀ z s, k (.hash z) s = (·, s) <$> call (R := HopsAns S) (.inl z)) (ω : Lots Y) (g : S.long.Streams)
    (s₀ : σ) (A : S.Holder α) :
    Prod.fst <$> (hopsLayered X I C F ω A).serve (hopsTimed C k fx st g) (s₀, none) =
      Prod.fst <$> (hopsOuter X I k fx st s₀ A).serve (hopsBelow C F false (fun _ => True) g ω.1) ((ω.2, fun _ => none), none) := by
  have key := serve_abs (hopsEndsAbs F (σ := σ))
    (h := fun c u => (fun r => (r.1.1, r.1.2, r.2)) <$>
      (hopsFront X I k fx st c u.1).serve (hopsBelow C F false (fun _ => True) g ω.1) u.2)
    (h' := fun c v => (fun r => (r.1.1, r.1.2, r.2)) <$> (hopsLayer X I C F ω.1 c v.1).serve (hopsTimed C k fx st g) v.2)
    (fun c u => by rw [Functor.map_map]; exact hopsEnds_low_step hk g ω.1 c u) A
    ((⟨0, fun _ _ => none⟩, s₀), (ω.2, fun _ => none), none)
  rw [hopsLayered, hopsOuter, serve_map, serve_map, serve_serve_pair, serve_serve_pair]
  simp only [Functor.map_map]
  exact (congrArg (Prod.fst <$> ·) key).symm.trans (Functor.map_map ..)

theorem hopsEnds_low (hk : ∀ z s, k (.hash z) s = (·, s) <$> call (R := HopsAns S) (.inl z)) (s₀ : σ) (A : S.Holder α) :
    hopsLowWorld X I C F k fx st s₀ A = hopsBelowWorld C F false (fun _ => True) (hopsOuter X I k fx st s₀ A) := by
  simp only [hopsLowWorld, hopsPlain, hopsBelowWorld, hopsLow_outer hk]

end SeedEngine.Specified.Proof
