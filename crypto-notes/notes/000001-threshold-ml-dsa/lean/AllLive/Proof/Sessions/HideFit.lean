import AllLive.Proof.Sessions.Hide
/-! # Seeds are drawn when they are shown: both couplings -/
noncomputable section
namespace AllLive.Proof
open Classical Function Common Common.Hop Couple Merge
open scoped ENNReal
variable {G : Setting} {α : Type}
namespace Hide
/-- Code with no call runs alike under any routes. -/
theorem quiet {Q Q' σ σ' : Type} {R : Q → Type} {R' : Q' → Type} {h : Side R σ} {h' : Host R' σ'} (low : (z : Low G) → Prog Q R z.Ans)
    (low' : (z : Low G) → Prog Q' R' z.Ans) {p : L G α} (c : Law.Calls (fun _ => true) p 0) (t t') :
    Le h h' (p.via low) t (p.via low') t' fun a u a' u' => a' = a ∧ u = t ∧ u' = t' :=
  Le.along (ok := fun _ => false) (I := fun u u' => u = t ∧ u' = t') (fun _ _ _ e => by cases e) p c t t' ⟨rfl, rfl⟩
theorem quiet_nonces (b : Fixed G) (gid i n fresh) : Law.Calls (fun _ => true) (nonces byDraw b gid i n fresh) 0 :=
  calls_map _ (calls_each (n := 0) fun _ => calls_map _ (calls_sample _))
theorem quiet_test (b : Fixed G) (gid i a lb) : Law.Calls (fun _ => true) (early.test b gid i a lb) 0 :=
  calls_add (m := 0) (calls_each (n := 0) fun _ => calls_map _ (calls_sample _)) fun _ => calls_add (m := 0) (calls_sample _) fun _ => trivial
variable {c : Outer.Written G} {n : ℕ} {S : Set (Wait G)}

/-! ## From early to the box -/
def first : Tie G (Tab (Joined G)) (Beneath G) := fun _ n S T u => Synced T u ∧ (∀ p, u.1.cells p = none) ∧ u.1.next ≤ n ∧
  ∀ w ∈ S, w.opened = false → (∃ v, u.1.made w.a.n = some ⟨(w.gid, w.i), w.a.sd, v⟩) ∧ w.a' = { w.a with sd := 0, fresh := 0 }
theorem first_keeps : Keeps (.plain (joinedHost G)) (sealHost G false) merge route (first c n S) := fun z T u _ i => by
  have spot {β : Type} (f : Dig × G.r.Wraps → β) (p : Spot G) : Le (.plain (joinedHost G)) (sealHost G false)
      (f <$> call (Sum.inr p)) T (f <$> toBox (.ask p)) u fun a T a' u => a' = a ∧ first c n S T u :=
    (Le.peek (J := fun a T a' u => a' = a ∧ first c n S T u) (law_spot p) ((law_ask p).trans (by rw [i.2.1, i.1.1]; rfl))
      (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, i.1.spot p v u.1, i.2⟩).map fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩
  have other (z : Low G) : Le (.plain (joinedHost G)) (sealHost G false) (call (Sum.inl z)) T (toSide z) u
      fun a T a' u => a' = a ∧ first c n S T u :=
    Le.peek (law_other z) ((law_side z).trans (by rw [i.1.2])) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, i.1.side z v, i.2⟩
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x with
    | commit gid j sd => exact spot (·.1) ((gid, j), sd)
    | commitPad gid j sd k => exact spot (·.2 k) ((gid, j), sd)
    | _ => exact other (.s _)
  all_goals exact other _
theorem fits_first (b : Fixed G) : Fits (.plain (joinedHost G)) (sealHost G false) (early.via merge) sealing b first where
  mono _ _ _ _ _ _ _ i l s := ⟨i.1, i.2.1, i.2.2.1.trans l, fun w hw => i.2.2.2 w (s hw)⟩
  read x c n S T u i := first_keeps.plain (plain_planted b x) i
  f y c n S T u i := first_keeps.plain (Plain.call (z := .f y) rfl) i
  mask i s lb k v K K' n S T u lv j := first_keeps.inner false b i s lb k v lv j
  close gid i c n S T u j hn hq := by
    refine Le.drawLeft (f := fun fresh => ((nonces byDraw b gid i n 0 >>= fun o => o.elim (pure none) fun y =>
      sample (unif Seed) >>= ends b gid i n fresh y).via merge)) _ fun fresh => ?_
    rw [Common.via_bind]
    refine (quiet merge route (quiet_nonces b gid i n 0) T u).bind fun o _ o' _ ⟨e, e1, e2⟩ => ?_
    subst e e1 e2
    cases o' with
    | none => exact Le.pure (.inl ⟨rfl, rfl, j.1, j.2.1, Nat.le_succ_of_le j.2.2.1, j.2.2.2⟩)
    | some y =>
      intro F F' _ le
      show avg ((unif Seed).bind fun sd => lawWith (joinedHost G) ((ends b gid i n fresh y sd).via merge) _) F ≤ avg (lawWith _ (_ <$> toBox _) _) F'
      rw [lawWith_map, law_close (gid, i) j.2.2.1 hq, avg_map', avg_bind', avg_bind']
      refine avg_le_avg fun sd _ => ?_
      rw [avg_ends, avg_map', if_neg Bool.false_ne_true, j.1.1]
      have made (v : Dig × G.r.Wraps) (u : Beneath G) (k : ∀ w ∈ S, w.opened = false →
          (∃ v, u.1.made w.a.n = some ⟨(w.gid, w.i), w.a.sd, v⟩) ∧ w.a' = { w.a with sd := 0, fresh := 0 }) :
          ∀ w ∈ insert (⟨i, gid, ⟨n, fresh, y, sd, v.1, cellsOf b.k.a.2 y + v.2⟩, ⟨n, 0, y, 0, v.1, cellsOf b.k.a.2 y + v.2⟩, false⟩ : Wait G) S,
          w.opened = false → (∃ v', update u.1.made n (some ⟨(gid, i), sd, v⟩) w.a.n = some ⟨(w.gid, w.i), w.a.sd, v'⟩) ∧
            w.a' = { w.a with sd := 0, fresh := 0 } := by
        rintro w (rfl | hw)
        · exact fun _ => ⟨⟨v, update_self ..⟩, rfl⟩
        · rw [update_of_ne (hn w hw).ne]; exact k w hw
      exact avg_peek (fun v => le _ _ _ _ (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, j.1, j.2.1, le_rfl, made v _ j.2.2.2⟩))
        fun v => le _ _ _ _ (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, j.1.spot ((gid, i), sd) v _, j.2.1, le_rfl, made v _ j.2.2.2⟩)
  shown w c n S T u i hn hw o := fun F F' _ le => by
    obtain ⟨⟨v, e⟩, e'⟩ := i.2.2.2 w hw o
    show avg (PMF.pure (w.a, T)) F ≤ avg (lawWith _ (_ <$> toBox (.send (.reveal w.a'.n))) u) F'
    rw [lawWith_map, e', law_reveal e, avg_map', avg_map', if_neg Bool.false_ne_true, avg_pure, avg_pure]
    refine le _ _ _ _ ⟨rfl, rfl, i.1, i.2.1, i.2.2.1, ?_⟩
    rintro y (rfl | hy)
    · exact nofun
    · show _ → (∃ v, update u.1.made w.a.n none y.a.n = _) ∧ _
      rw [update_of_ne hy.2]; exact i.2.2.2 y hy.1
  test w lb c n S T u i _ _ _ := (quiet merge route (quiet_test b w.gid w.i w.a lb) T u).mono fun _ _ _ _ ⟨e, e1, e2⟩ =>
    ⟨e, e1 ▸ e2 ▸ ⟨i.1, i.2.1, i.2.2.1, fun v hv => i.2.2.2 v hv.1⟩⟩

/-! ## From the box to late -/
def second (b : Fixed G) : Tie G (Beneath G) (Tab (Joined G)) := fun c n S u T => Synced T u ∧
  (∀ gid j sd, u.1.cells ((gid, j), sd) = c (gid, j, sd)) ∧ u.1.next ≤ n ∧ ∀ w ∈ S, w.opened = false →
    (∃ sd, u.1.made w.a.n = some ⟨(w.gid, w.i), sd, (w.a.cm, w.a.sw - cellsOf b.k.a.2 w.a.y)⟩) ∧ w.a' = w.a
/-- The cells that do not lie at a seed. -/
def away : Low G → Bool | .s (.commit ..) | .s (.commitPad ..) => false | _ => true
variable {b : Fixed G} {u : Beneath G} {T : Tab (Joined G)}
theorem second_away (z : Low G) (u T) (hz : away z) (i : second b c n S u T) :
    Le (.plain (sealHost G true)) (joinedHost G) (route z) u (merge z) T fun a u a' T => a' = a ∧ second b c n S u T := by
  have other (z : Low G) : Le (.plain (sealHost G true)) (joinedHost G) (toSide z) u (call (Sum.inl z)) T
      fun a u a' T => a' = a ∧ second b c n S u T :=
    Le.peek ((law_side z).trans (by rw [i.1.2])) (law_other z) (fun _ => ⟨rfl, i⟩) fun v _ => ⟨rfl, i.1.side z v, i.2⟩
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x with
    | commit gid j sd => cases hz
    | commitPad gid j sd k => cases hz
    | _ => exact other (.s _)
  all_goals exact other _
theorem second_spot (i : second b c n S u T) (gid j sd) (f : Dig × G.r.Wraps → α) : Le (.plain (sealHost G true)) (joinedHost G)
    (f <$> toBox (.ask ((gid, j), sd))) u ((c (gid, j, sd)).elim (f <$> call (Sum.inr ((gid, j), sd))) fun v => pure (f v)) T
      fun a u a' T => a' = a ∧ second b c n S u T := by
  have e := law_ask (late := true) (u := u) ((gid, j), sd)
  rw [i.2.1, i.1.1] at e
  cases k : c (gid, j, sd) with
  | some v =>
    rw [k] at e
    exact Le.congr (Le.pure (a := f v) ⟨rfl, i⟩) ((lawWith_map ..).trans ((congrArg (PMF.map _) e).trans (PMF.pure_map ..))) rfl
  | none =>
    rw [k] at e
    exact (Le.peek (J := fun a u a' T => a' = a ∧ second b c n S u T) e (law_spot _) (fun _ => ⟨rfl, i⟩)
      fun v _ => ⟨rfl, i.1.spot _ v u.1, i.2⟩).map fun _ _ _ _ e => ⟨by rw [e.1], e.2⟩
theorem fits_second (b : Fixed G) : Fits (.plain (sealHost G true)) (joinedHost G) sealing (late.via merge) b (second b) where
  mono _ _ _ _ _ _ _ i l s := ⟨i.1, i.2.1, i.2.2.1.trans l, fun w hw => i.2.2.2 w (s hw)⟩
  read x c n S u T i := by
    cases x with
    | commit gid j sd =>
      refine (second_spot i gid j sd (·.1)).congr rfl (congrArg (lawWith _ · T) ?_)
      show ((c (gid, j, sd)).elim _ _ : L G _).via merge = _
      cases c (gid, j, sd) <;> rfl
    | commitPad gid j sd k =>
      refine (second_spot i gid j sd (·.2 k)).congr rfl (congrArg (lawWith _ · T) ?_)
      show ((c (gid, j, sd)).elim _ _ : L G _).via merge = _
      cases c (gid, j, sd) <;> rfl
    | expandA rho => exact Le.along second_away (planted b (.expandA rho)) (calls_ite trivial ⟨le_rfl, fun _ => trivial⟩) _ _ i
    | _ => exact Le.along second_away (call (Low.s _)) ⟨le_rfl, fun _ => trivial⟩ _ _ i
  f y c n S u T i := Le.along second_away (call (Low.f y)) ⟨le_rfl, fun _ => trivial⟩ _ _ i
  mask i s lb k v K K' n S u T lv j := by
    show Le _ _ ((inner false b i s lb k v K).via route) u ((inner false b i s lb k v K').via merge) T _
    unfold inner
    rw [Common.via_map, Common.via_map]
    refine (Le.along second_away _ (calls_each (n := 0) fun x => calls_ite ?_ (calls_pure _)) _ _ j).map
      fun _ _ _ _ e => ⟨by rw [e.1], lv, rfl, e.2⟩
    exact ⟨le_rfl, fun _ => trivial⟩
  close gid i c n S u T j hn hq := by
    show Le _ _ _ _ ((nonces byDraw b gid i n 0 >>= _).via merge) _ _
    rw [Common.via_bind]
    refine (quiet route merge (quiet_nonces b gid i n 0) u T).bind fun o _ o' _ ⟨e, e1, e2⟩ => ?_
    subst e e1 e2
    cases o' with
    | none => exact Le.pure (.inl ⟨rfl, rfl, j.1, j.2.1, Nat.le_succ_of_le j.2.2.1, j.2.2.2⟩)
    | some y =>
      intro F F' _ le
      show avg (lawWith (sealHost G true) (_ <$> toBox _) _) F ≤ avg ((unif (Dig × G.r.Wraps)).bind fun v => PMF.pure _) F'
      rw [lawWith_map, law_close (gid, i) j.2.2.1 hq, avg_map', avg_bind', avg_bind']
      refine avg_le fun sd => ?_
      rw [avg_map', if_pos rfl, peek, Option.elim, avg_map']
      refine avg_le_avg fun v _ => ?_
      rw [avg_pure]
      refine le _ _ _ _ (.inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, j.1, j.2.1, le_rfl, ?_⟩)
      rintro w (rfl | hw)
      · exact fun _ => ⟨⟨sd, by simp only [update_self, add_sub_cancel_left, Option.getD_some]⟩, rfl⟩
      · show _ → (∃ sd, update _ n _ w.a.n = _) ∧ _
        rw [update_of_ne (hn w hw).ne]; exact j.2.2.2 w hw
  shown w c n S u T i hn hw o := fun F F' _ le => by
    obtain ⟨⟨sd₀, e⟩, e'⟩ := i.2.2.2 w hw o
    show avg (lawWith (sealHost G true) (_ <$> toBox (.send (.reveal w.a.n))) u) F ≤ avg ((unif Seed).bind fun sd => PMF.pure _) F'
    rw [lawWith_map, e', law_reveal e, avg_map', avg_map', if_pos rfl, avg_bind']
    refine avg_le_avg fun sd _ => ?_
    rw [avg_pure]
    refine le _ _ _ _ ⟨rfl, rfl, i.1, fun gid j x => ?_, i.2.2.1, ?_⟩
    · show update u.1.cells ((w.gid, w.i), sd) _ ((gid, j), x) = update c (w.gid, w.i, sd) _ (gid, j, x)
      by_cases k : (gid, j, x) = (w.gid, w.i, sd)
      · cases k; rw [update_self, update_self]
      · rw [update_of_ne k, update_of_ne fun h => k (by cases h; rfl), i.2.1]
    · rintro y (rfl | hy)
      · exact nofun
      · show _ → (∃ v, update u.1.made w.a.n none y.a.n = _) ∧ _
        rw [update_of_ne hy.2]; exact i.2.2.2 y hy.1
  test w lb c n S u T i _ _ _ := (quiet route merge (quiet_test b w.gid w.i w.a lb) u T).mono fun _ _ _ _ ⟨e, e1, e2⟩ =>
    ⟨e, e1 ▸ e2 ▸ ⟨i.1, i.2.1, i.2.2.1, fun v hv => i.2.2.2 v hv.1⟩⟩
end Hide
end AllLive.Proof
