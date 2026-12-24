import Sylvanite.Proof.Impl.Ind.ShippedGood
/-! One call of the simulator, over the clients and over `core`. -/
open Aeneas Aeneas.Std sylvanite_bridge
namespace Sylvanite.Ind.Shipped
open Final hiding Bytes
open Final.Model Final.Scheme Final.Cl Privacy Function Impl Impl.Tok Tok Tok.Engine Holder holder
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak : Type} {S : Scheme Q R Leak} {X : S.ClientSim} {e : Bool} {H : ∀ q, R q}
  {shows : Bool} {g : Config} {sh : sylvanite_core.scheme.Shape} {short : Bytes → Comp Q R (Option Bytes)}

variable (H shows) in
def Owes (c : Back X) (d : Ideal g) (a : ℕ) (y : List Bytes) : Prop := ∀ r t, d.job a = .got r t () →
  (d.inputs a).isSome ∧ r ∈ c.2.keys.map Prod.fst ∧ (shows → y = (d.given a).map (valueAt X H c.2.keys r t X.one))

theorem Owes.mono {c c' : Back X} {d : Ideal g} {a y} (p : Owes H shows c d a y) (h : Grown c c') : Owes H shows c' d a y :=
  fun r t e => by
    obtain ⟨x, y, z⟩ := p r t e
    refine ⟨x, h.mem y, ?_⟩
    obtain ⟨_, _, _, -, -, w⟩ := h
    rwa [w, valueAt_append y]

theorem Grown.refl (c : Back X) : Grown c c := ⟨[], [], [], by simp, by simp, by simp⟩

abbrev TieRes := Shown × (Bool × Bool) × Seat × ℕ

variable (H shows) in
def TiePost (c : Back X) (d' : Ideal g) (v a : ℕ) (x : Seat) (i : ℕ) (y : List Bytes) : Prop :=
  (∀ k', d'.link v = some (some k') → TieSeat c d' v k' x i) ∧ Owes H shows c d' a y

/-- The link that Blind and Finalize start from. -/
def Link.now (k : Link) (read : Bool) (p : ℕ) : Link := if read && decide (k.era < p) then { k with era := p, due := 0 } else k

/-- Job `a` and the link are set. -/
theorem TiePost.set {c : Back X} {d d' : Ideal g} {v k x i a y} {k' : Link} {x' : Seat} {z : Stage Unit}
    (p : TieSeat c d v k x i) (l : d'.link v = some (some k')) (j : d'.job = update d.job a z) (inp : d'.inputs = d.inputs)
    (per : d'.period = d.period) (ref : k'.ref = k.ref) (ld : x'.loaded = x.loaded)
    (ph : ∀ b, b ≠ a → x'.phase b = x.phase b) (due : k'.era < d.period ∨ k'.due ≤ x'.spent)
    (sent : ∀ j r t, x'.phase a = .sent j r t → z = .sent v r t ∧ (d.inputs a).isSome ∧
      c.1.2[j]? = some (r, t, d.given a) ∧ r ∈ c.2.keys.map Prod.fst)
    (back : ∀ r t, z = .sent v r t → (x'.phase a).isSent)
    (got : ∀ r t, z = .got r t () → (d.inputs a).isSome ∧ r ∈ c.2.keys.map Prod.fst ∧
      (shows → y = (d.given a).map (valueAt X H c.2.keys r t X.one))) : TiePost H shows c d' v a x' i y := by
  refine ⟨fun k'' h => ?_, fun r t h => ?_⟩
  · cases l.symm.trans h
    refine ⟨fun b n r t h => ?_, fun b r t h => ?_, per ▸ due, fun h => ref ▸ p.key (ld ▸ h)⟩
    · simp only [j, inp, Ideal.given]
      by_cases w : b = a
      · subst w; rw [update_self]; exact sent n r t h
      · rw [update_of_ne w]; exact p.sent b n r t (ph b w ▸ h)
    · rw [j] at h
      by_cases w : b = a
      · subst w; rw [update_self] at h; exact back r t h
      · rw [update_of_ne w] at h; exact ph b w ▸ p.back b r t h
  · rw [j, update_self] at h
    simpa only [inp, Ideal.given] using got r t h

theorem now_due {d : Ideal g} {k : Link} {x : Seat} (h : k.era < d.period ∨ k.due ≤ x.spent) :
    (k.now true d.period).due ≤ (if decide (k.era < d.period) then { x with spent := 0 } else x).spent := by
  unfold Link.now; by_cases w : k.era < d.period
  · simp [w]
  · simpa [w] using h

variable [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

variable (H e shows) in
/-- The program `p` over the clients against `p` over `core`; `P` holds of the result. -/
def Both' (c : Back X) (n i : ℕ) (xs y : List Bytes) (P : Back X → TieRes → List Bytes → Prop)
    (p : ∀ D, Sim (rom Q R) D Leak TieRes) : Prop :=
  Lift (fun o o' => o.1.1 = o'.1 ∧ o.2.2 = o'.2 ∧ Level H o.2 (o.1.2.1, o.1.1.2.2.2) ∧ Grown c o.2 ∧ P o.2 o.1.1 o.1.2.2) 0
    ((flat (back X e) (wrap (turn i xs) (p Unit) (n, y)) c).eval H) ((flat (core X e ⊤) (p X.Dev) c.2).eval H)

section
variable (hX : SimLaws X H) {c : Back X} {n j i xs y P} (l : Level H c (n, j))
include l

theorem quiet {a b x} (h : P c (a, b, x, j) y) : Both' e H c n i xs y P fun _ => pure (a, b, x, j) :=
  Lift.pure ⟨rfl, rfl, l, .refl _, h⟩

theorem load_level {ld o} (m : May H (core X e ⊤ (.load ld) c.2) o) :
    Level H ((c.1.1 ++ [o.1.2], c.1.2), o.2) (n + 1, j) :=
  have u := (may_load m).1
  ⟨by simp [show n = _ from l.loads], l.starts, u ▸ l.len, u ▸ l.fine⟩

theorem load_step {β} (ld r) (q : Comp Q R β) (f : β → Shown) (out b) {x x' : Seat}
    (yes : ∀ c' a, Grown c c' → c'.1.1[n]? = some (some r) → r ∈ c'.2.keys.map Prod.fst → P c' (a, b, x', j) y)
    (no : ∀ c', Grown c c' → P c' (out, b, x, j) y) :
    Both' e H c n i xs y P fun _ => call (RG := Core.Ans Leak) (.load ld) >>= fun o =>
      if o.2 = some r then (fun z => (f z, b, x', j)) <$> alone (hon q) else pure (out, b, x, j) := by
  simp only [Both', wrap_bind, wrap_call, turn, bind_map_left, flat_bind, flat_call, back_load, eval_bind]
  refine Lift.bind_same _ fun o m => ?_
  obtain ⟨u, ⟨ks, w⟩, mem⟩ := may_load m
  have gr : Grown c ((c.1.1 ++ [o.1.2], c.1.2), o.2) := ⟨_, [], ks, rfl, by simp, w⟩
  have l' := load_level l m
  split_ifs with p
  · simp only [wrap_map, wrap_alone, Functor.map_map, flat_map, flat_hon, eval_map]
    exact Lift.of_map _ _ _ fun _ _ => ⟨rfl, rfl, l', gr, yes _ _ gr (by simp [show n = _ from l.loads, p]) (mem _ p)⟩
  · exact Lift.pure ⟨rfl, rfl, l', gr, no _ gr⟩

include hX in
theorem start_step {r} (k : c.1.1[i]? = some (some r)) (t) (f : Option Bytes → Shown × (Bool × Bool) × Seat)
    (h : ∀ c' o, Grown c c' → c'.1.2[j]? = some (r, t, xs) → P c' ((f o).1, (f o).2.1, (f o).2.2, j + 1) y) :
    Both' e H c n i xs y P fun _ => (fun o => ((f o.2).1, (f o.2).2.1, (f o.2).2.2, j + 1)) <$>
      call (RG := Core.Ans Leak) (.start (some r) t (xs.map List.length)) := by
  simp only [Both', wrap_map, wrap_call, turn, Functor.map_map, flat_map, flat_call, back_start, eval_map]
  rw [show c.1.1.getD i none = some r by simp [k]]
  refine Lift.of_map _ _ _ fun o m => ?_
  obtain ⟨u, a, b, d⟩ := may_start hX m
  have gr : Grown c ((c.1.1, c.1.2 ++ [(r, t, xs)]), o.2) := ⟨[], _, [], by simp, rfl, by simp [u]⟩
  have hj : j = c.1.2.length := l.starts
  refine ⟨rfl, rfl, ⟨l.loads, by simp [hj], by simp [b, l.len], fun j' st a' y z => ?_⟩, gr, h _ _ gr (by simp [hj])⟩
  simp only [b, List.getElem?_append, l.len] at y z
  split_ifs at y z
  · exact l.fine _ _ _ y z
  · obtain ⟨-, rfl⟩ := List.getElem?_singleton ▸ z |> Option.ite_none_right_eq_some.1 |>.imp id Option.some.inj
    obtain ⟨-, y⟩ := List.getElem?_singleton ▸ y |> Option.ite_none_right_eq_some.1
    simpa using d st (Option.some.inj y)

include hX in
theorem finish_step {m r t} (p : c.1.2[m]? = some (r, t, xs)) (resp) (f : Bool → Shown × (Bool × Bool) × Seat)
    (no : ∀ c', Grown c c' → P c' ((f false).1, (f false).2.1, (f false).2.2, j) y)
    (yes : ∀ c' y', Grown c c' → (e → y' = xs.map (valueAt X H c'.2.keys r t X.one)) →
      P c' ((f true).1, (f true).2.1, (f true).2.2, j) y') :
    Both' e H c n i xs y P fun _ => (fun o => ((f o.2.isSome).1, (f o.2.isSome).2.1, (f o.2.isSome).2.2, j)) <$>
      call (RG := Core.Ans Leak) (.finish m resp) := by
  have y' : c.1.2.getD m default = (r, t, xs) := by simp [p]
  simp only [Both', wrap_map, wrap_call, turn, Functor.map_map, flat_map, flat_call, eval_map, eval_back_finish hX,
    PMF.map_comp, y']
  refine Lift.of_map _ _ _ fun o w => ?_
  obtain ⟨u, a, b, d⟩ := may_finish hX w
  have gr : Grown c (c.1, o.2) := ⟨[], [], [], by simp, by simp, by simp [u]⟩
  have l' : Level H (c.1, o.2) (n, j) :=
    ⟨l.loads, l.starts, a.trans l.len, fun j st a y z => b j st _ y fun st y => l.fine _ _ _ y z⟩
  obtain ⟨⟨lk, _ | ds⟩, o⟩ := o
  · exact ⟨rfl, rfl, l', gr, no _ gr⟩
  · refine ⟨rfl, rfl, l', gr, yes _ _ gr fun w => ?_⟩
    show outputsAt _ _ _ _ ds = _
    rw [d ds _ rfl (fun st w => l.fine _ _ _ w p) w, outputsAt]
    exact List.ext_getElem (by simp) (by simp)
end

theorem Both'.ite {c : Back X} {n i xs y P} {C : Prop} {d : Decidable C} {a b : ∀ D, Sim (rom Q R) D Leak TieRes}
    (x : C → Both' e H c n i xs y P a) (z : ¬ C → Both' e H c n i xs y P b) :
    Both' e H c n i xs y P fun D => @_root_.ite _ C d (a D) (b D) := by
  by_cases w : C
  · simpa only [if_pos w] using x w
  · simpa only [if_neg w] using z w

theorem serve_step (hX : SimLaws X H) (he : shows → e) (ho : 0 < sh.outputs.val) {c : Back X} {n j i y}
    (l : Level H c (n, j)) {d : Ideal g} {v k x} (o : d.link v = some (some k)) (p : TieSeat c d v k x i) (w E)
    (q : Owes H shows c d (jobOf w) y) (nb : ¬ Barred d.job v w) :
    Both' e H c n i (d.given (jobOf w)) y
      (fun c' r y' => TiePost H shows c' (d.act v k E r.2.1.1 r.2.1.2 w) v (jobOf w) r.2.2.1 (if x.loaded then i else n) y')
      fun _ => serve g sh short w E (d.see k w) x j := by
  have p' : ∀ {c'}, Grown c c' → TieSeat c' d v k x (if x.loaded then i else n) := fun gr =>
    { p.mono gr with key := fun h => by rw [if_pos h]; exact (p.mono gr).key h }
  have stay : ∀ {c'}, Grown c c' → TiePost H shows c' d v (jobOf w) x (if x.loaded then i else n) y := fun gr =>
    ⟨fun k' h => by cases o.symm.trans h; exact p' gr, q.mono gr⟩
  have ld : ∀ c', Grown c c' → ¬ x.loaded → c'.1.1[n]? = some (some k.ref) → k.ref ∈ c'.2.keys.map Prod.fst →
      TiePost H shows c' d v (jobOf w) { x with loaded := true } (if x.loaded then i else n) y := fun c' gr h a b =>
    ⟨fun k' z => by cases o.symm.trans z; exact { p.mono gr with key := fun _ => by rw [if_neg h]; exact ⟨a, b⟩ }, q.mono gr⟩
  -- the job and its phase stay
  have idle : ∀ {d' : Ideal g} {k' : Link} {x' : Seat}, d'.link v = some (some k') →
      d'.job = update d.job (jobOf w) (d.job (jobOf w)) → d'.inputs = d.inputs → d'.period = d.period → k'.ref = k.ref →
      x'.loaded = x.loaded → x'.phase = x.phase → (k'.era < d.period ∨ k'.due ≤ x'.spent) →
      TiePost H shows c d' v (jobOf w) x' (if x.loaded then i else n) y := fun a b c' d' e' f ph du =>
    .set (p' (.refl _)) a b c' d' e' f (fun _ _ => by rw [ph]) du (fun _ _ _ h => p.sent _ _ _ _ (ph ▸ h))
      (fun _ _ h => ph ▸ p.back _ _ _ h) q
  have nref : ∀ r, (k.now r d.period).ref = k.ref := fun r => by unfold Link.now; split <;> rfl
  cases w <;> simp only [serve, Ideal.see]
  case Validate pk =>
    refine .ite (fun _ => quiet l (stay (.refl _))) fun h => ?_
    refine (congrArg _ (funext fun D => ?_)).mp (load_step l (.full (b pk) (some k.ref)) k.ref
      (if g.trusted then Option.toList <$> short (b pk) else pure []) (fun y => (0, some (.ok y))) (0, some (.error .Key))
      (false, false) (x := x) (x' := { x with loaded := true }) (fun c' _ gr => ld c' gr h) fun _ => stay)
    simp only [Holder.simKey, bind_map_left]
    congr 1; funext o
    by_cases a : o.2 = some k.ref <;> simp [a]
  case Load z =>
    refine .ite (fun _ => quiet l (stay (.refl _))) fun _ => .ite (fun _ => quiet l (stay (.refl _))) fun h => ?_
    refine (congrArg _ (funext fun D => ?_)).mp (load_step l (.short (b z) k.ref) k.ref
      (pure []) (fun y => (0, some (.ok y))) (0, some (.error .Key))
      (false, false) (x := x) (x' := { x with loaded := true }) (fun c' _ gr => ld c' gr h) fun _ => stay)
    simp only [Holder.simKey, Bool.not_true, Bool.false_eq_true, if_false, bind_map_left]
    congr 1; funext o
    by_cases a : o.2 = some k.ref <;> simp [a]
  case Cancel a =>
    refine .ite (fun h => quiet l (idle (k' := k) (by simp [Ideal.act]) ?_ rfl rfl rfl rfl rfl p.due)) fun h => quiet l ?_
    · simp only [Ideal.act, jobOf]; congr 1
      cases z : d.job a.val <;> simp only [Stage.close]
      split
      · subst v; simp [p.back _ _ _ z] at h
      · rfl
    · refine .set (k' := k) (z := (d.job a.val).close v) (p' (.refl _)) (by simp [Ideal.act]) rfl rfl rfl rfl rfl
        (fun _ z => update_of_ne z ..) p.due (by simp [jobOf]) (fun r t z => ?_) fun r t z => q r t ?_
      · cases u : d.job a.val <;> simp only [u, Stage.close] at z <;> try cases z
        split at z <;> cases z; contradiction
      · cases u : d.job a.val <;> simp only [u, Stage.close, jobOf] at z ⊢ <;> try cases z
        · split at z <;> cases z
        · rfl
  case Blind a t _ _ =>
    have act : ∀ go ok, let d' := d.act v k E go ok (.Blind a t ‹_› ‹_›)
        d'.link v = some (some (k.now E.read d.period)) ∧ d'.inputs = d.inputs ∧ d'.period = d.period := fun _ _ =>
      ⟨by simp [Ideal.act, Link.now], rfl, rfl⟩
    have jb : (d.act v k E false false (.Blind a t ‹_› ‹_›)).job = update d.job a.val (d.job a.val) := by
      simp only [Ideal.act]; cases d.job a.val <;> rfl
    refine .ite (fun h => quiet l (idle (act ..).1 jb rfl rfl (nref _) rfl rfl ?_)) fun h => ?_
    · simpa [Link.now, show E.read = false by simpa using h] using p.due
    have rd : E.read = true := by simpa using h
    let x₁ : Seat := if decide (k.era < d.period) then { x with spent := 0 } else x
    have du : _ ≤ x₁.spent := now_due p.due
    have xl : x₁.loaded = x.loaded := by simp only [x₁]; split <;> rfl
    have xp : x₁.phase = x.phase := by simp only [x₁]; split <;> rfl
    have id'' := idle (x' := x₁) (act false false).1 jb rfl rfl (nref _) xl xp (.inr (rd ▸ du))
    refine .ite (fun _ => quiet l id'') fun ft => .ite (fun _ => quiet l id'') fun z => .ite (fun _ => quiet l id'') fun _ => ?_
    have z₁ : x.loaded = true ∧ (x.phase a.val).isSent = false := by
      simpa [xl, xp] using show ¬ (!x₁.loaded || (x₁.phase a.val).isSent) = true from z
    have fr : d.job a.val = .fresh := by
      simp only [Barred] at nb
      cases u : d.job a.val <;> simp only [u, not_true_eq_false, ne_eq, not_not] at nb
      · rfl
      · subst nb; simp [p.back _ _ _ u] at z₁
    have sm : (d.inputs a.val).isSome := by
      cases u : d.inputs a.val
      · have := (not_not.1 ft).1; simp [u] at this; omega
      · rfl
    have fin : ∀ c' (ok : Bool) ph, Grown c c' → (ph = if ok then .sent j k.ref (b t) else .over) →
        (ok → c'.1.2[j]? = some (k.ref, b t, d.given a.val)) →
        TiePost H shows c' (d.act v k E true ok (.Blind a t ‹_› ‹_›)) v a.val { x₁ with phase := update x₁.phase a.val ph }
          (if x.loaded then i else n) y := fun c' ok ph gr e s =>
      .set (z := if ok then .sent v k.ref (b t) else .over) (p' gr) (act ..).1 (by simp only [Ideal.act, fr]) rfl rfl (nref _) xl
        (fun _ z => by simp [z, xp]) (.inr (rd ▸ du))
        (by cases ok <;> simp only [e, update_self] <;> rintro _ _ _ ⟨⟩
            exact ⟨rfl, sm, s rfl, ((p.mono gr).key z₁.1).2⟩)
        (by cases ok <;> simp [e, Phase.isSent]) (by cases ok <;> simp)
    cases E.coins
    · exact quiet l (fin _ false _ (.refl _) rfl nofun)
    · simp only [if_true, Holder.simJob, Functor.map_map]
      refine (congrArg _ (funext fun D => ?_)).mp (start_step hX l (p.key z₁.1).1 (b t)
        (fun y => ((0, some ((y.map ([·])).elim (.error .Blind) .ok)), (true, y.isSome),
          { x₁ with phase := update x₁.phase a.val (if y.isSome then .sent j k.ref (b t) else .over) }))
        fun c' o gr s => fin c' _ _ gr rfl fun _ => s)
      congr 1; funext ⟨_, o⟩; cases o <;> rfl
  case Finalize a z _ =>
    have act : let d' := d.act v k E false false (.Finalize a z ‹_›)
        d'.link v = some (some (k.now E.read d.period)) ∧ d'.job = update d.job a.val (d.job a.val) ∧
          d'.inputs = d.inputs ∧ d'.period = d.period := by
      simp only [Ideal.act, Link.now]; split
      · rename_i h; simp at h
      · simp [*]
    refine .ite (fun h => quiet l (idle act.1 act.2.1 act.2.2.1 act.2.2.2 (nref _) rfl rfl ?_)) fun h => ?_
    · simpa [Link.now, show E.read = false by simpa using h] using p.due
    have rd : E.read = true := by simpa using h
    let x₁ : Seat := if decide (k.era < d.period) then { x with spent := 0 } else x
    have du : _ ≤ x₁.spent := now_due p.due
    have xl : x₁.loaded = x.loaded := by simp only [x₁]; split <;> rfl
    have xp : x₁.phase = x.phase := by simp only [x₁]; split <;> rfl
    have id'' := idle (x' := x₁) act.1 act.2.1 act.2.2.1 act.2.2.2 (nref _) xl xp (.inr (rd ▸ du))
    refine .ite (fun _ => quiet l id'') fun s => .ite (fun _ => quiet l id'') fun rm => ?_
    obtain ⟨m, r, t, ph⟩ : ∃ m r t, x.phase a.val = .sent m r t := by
      replace s : ¬ (!(x₁.phase a.val).isSent) = true := s
      rw [xp] at s; cases u : x.phase a.val <;> simp_all [Phase.isSent]
    obtain ⟨jb, sm, ss, mem⟩ := p.sent _ _ _ _ ph
    have go : ∀ ok, let d' := d.act v k E true ok (.Finalize a z ‹_›)
        let up := (E.first.wrote && !(E.first.saved && ok && E.second.wrote)).toNat
        d'.link v = some (some { k.now true d.period with due := (k.now true d.period).due + up }) ∧
        d'.job = update d.job a.val (if !E.first.saved then .sent v r t else if ok then .got r t () else .over) ∧
          d'.inputs = d.inputs ∧ d'.period = d.period := fun ok => by
      have : d.count.val < g.limit.val ∧ (k.now true d.period).due < g.burst.val := by
        exact ⟨by simpa using (not_or.1 rm).1, du.trans_lt (not_le.1 (not_or.1 rm).2)⟩
      simp only [Ideal.act, Link.now, rd] at this ⊢
      split
      · rename_i u _; rw [jb] at u; cases u; simp
      · rename_i u; exact (u _ _ _ jb (by simpa [rd] using this)).elim
    refine .ite (fun sv => quiet l ?_) fun sv => ?_
    · obtain ⟨a₁, a₂, a₃, a₄⟩ := go false
      refine idle a₁ (by rw [a₂, if_pos sv]; simp only [jobOf, jb]) a₃ a₄ (nref _) xl xp (.inr ?_)
      exact Nat.add_le_add du (Bool.toNat_le _)
    have sv' : E.first.saved = true := by simpa using sv
    have fin : ∀ c' (ok : Bool) y', Grown c c' → (ok → e → y' = (d.given a.val).map (valueAt X H c'.2.keys r t X.one)) →
        TiePost H shows c' (d.act v k E true ok (.Finalize a z ‹_›)) v a.val { x₁ with
          phase := update x₁.phase a.val .over, spent := if ok && E.second.saved then x₁.spent else x₁.spent + 1 }
          (if x.loaded then i else n) y' := fun c' ok y' gr s => by
      obtain ⟨a₁, a₂, a₃, a₄⟩ := go ok
      refine .set (p' gr) a₁ a₂ a₃ a₄ (nref _) xl (fun _ z => by simp [z, xp]) (.inr ?_) (by simp)
        (by cases ok <;> simp [sv']) ?_
      · cases ok <;> cases u : E.second.saved <;> simp [u, sv', Write.wrote] <;> first | omega |
          exact Nat.add_le_add du (Bool.toNat_le _)
      · cases ok <;> simp only [sv', Bool.not_true, Bool.false_eq_true, if_false, if_true] <;> rintro _ _ ⟨⟩
        exact ⟨sm, gr.mem mem, fun w => s rfl (he w)⟩
    erw [show x₁.phase a.val = _ from xp ▸ ph]
    simp only [Holder.simJob, Functor.map_map]
    refine (congrArg _ (funext fun D => ?_)).mp (finish_step hX l ss (b z)
      (fun y => ((if y then 2 else 1, some (if y then .ok [] else .error .Verify)), (true, y), { x₁ with
          phase := update x₁.phase a.val .over, spent := if y && E.second.saved then x₁.spent else x₁.spent + 1 }))
      (fun c' gr => fin c' false _ gr nofun) fun c' y' gr s => fin c' true y' gr fun _ => s)
    congr 1; funext ⟨_, o⟩; cases o <;> rfl

end Sylvanite.Ind.Shipped
