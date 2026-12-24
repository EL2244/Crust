import Graupel.Adaptive.Keygen.Proof.RoundsBack.Masks.Base
/-! # The layer over the code of h, above a host below: an order, with the change as its last call -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Wire.Hide.Veil
open Classical Finset Function Common Common.Threshold
open Graupel.Keygen.Whole (Names Point View Draw Padded Halves Public honest)
open Graupel.Keygen.Links (Tools Seat Order Message)
open Graupel.Keygen.Links.Counts (step_none step_some)
open Graupel.Keygen.Links.Trim (Near Calm leaves_seq leaves_all)
open RoundsBack (Tapes sheets posed primed exacted priming)
open Back.Gather (Low low known)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {e : Spare} {U : Back.Under T N F}
  {Pb : Public} {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {y : Tapes} {S : Stand} {α : Type}

/-! ## Laws over the host below -/
variable (T N F Pb) in
/-- Code on oracles and tables, over the calls below. -/
def up (p : Base Λ α) : RoundsBack.Lower Λ T N F α := p.via (lift (relay T N F Pb))
theorem law_lower (p : Below T N F α) (n : Notes Λ) (l : Low U) :
    lawWith (sheets U) (RoundsBack.lower N p) (n, l) = (lawWith (low U) p l).map fun r => (r.1, n, r.2) := by
  rw [RoundsBack.lower, lawWith_via]
  refine Eq.trans (lawWith_congr (Inv := fun u => u.1 = n) (h' := fun z u => (low U z u.2).map fun r => (r.1, n, r.2))
    (fun z u e => ?_) (fun z u e r hr => ?_) p rfl) (lawWith_abs (h := low U) (n, ·) (fun _ _ => rfl) p l).symm
  · rw [lawWith_call, ← e]; simp only [sheets, under, lawWith_map, lawWith_call, PMF.map_comp]; rfl
  · rw [lawWith_call] at hr
    simp only [sheets, under, lawWith_map, lawWith_call, PMF.map_comp] at hr
    obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact e
theorem law_up (p : Base Λ α) (n : Notes Λ) (l : Low U) :
    lawWith (sheets U) (up T N F Pb p) (n, l) = (lawWith (tables U Pb) p (l, n)).map fun r => (r.1, r.2.2, r.2.1) := by
  rw [up, lawWith_via]
  refine (lawWith_abs (h := tables U Pb) Prod.swap (fun x t => ?_) p (l, n)).symm
  rcases x with z | x
  · exact ((law_lower (relay T N F Pb z) t.2 t.1).trans (by simp only [tables, Keygen.Links.both, PMF.map_comp]; rfl)).symm
  · rw [lift, note, lawWith_call]
    rcases x with z | _ | _ | _ <;> simp only [sheets, under, tables, Keygen.Links.both, noting, Prod.fst_swap, Prod.snd_swap]
    · cases t.2 z
      · simp only [Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
      · simp only [Option.elim_some, lawWith_pure, PMF.pure_map]; rfl
    all_goals simp only [lawWith_pure, PMF.pure_map]; rfl
variable (T N F) in
/-- The recorded change goes below. -/
def flush (l : Option Tamper.Change) : RoundsBack.Lower Λ T N F Unit :=
  l.elim (pure ()) fun x => RoundsBack.lower N (call (Sum.inl (Sum.inl (Sum.inr x))))
variable (T h) in
/-- The draws of a party other than h after its message. -/
def post (y : Tapes) (i : Party) : Option Message × Desk Λ → Option Message × Desk Λ
  | (some m, k) => if i = h then (some m, k) else let z := exacted T (y i).1 (k.seats i) m; (some z.2, { k with seats := update k.seats i z.1 })
  | r => r
theorem spread_via {Q : Type} {R : Q → Type} (ask : (z : Ask) → Prog Q R z.Ans) (k : Desk Λ) (s x) :
    (RoundsBack.spread T N call k s x : Base Λ _).via (lift ask) = RoundsBack.spread T N ask k s x := by
  simp only [RoundsBack.spread, Keygen.Links.among, via_map, via_each, apply_ite (Prog.via (lift ask)), via_pure]
  refine congrArg (_ <$> each 128 ·) (funext fun i => congrArg (ite _ · _) (congrArg (_ <$> each 128 ·) (funext fun j =>
    congrArg (ite _ · _) (congrArg _ (real_via ..)))))
theorem primed_via {Q : Type} {R : Q → Type} (ask : (z : Ask) → Prog Q R z.Ans) (k : Desk Λ) (i r) :
    (primed y k i r : Base Λ _).via (lift ask) = primed y k i r := by
  unfold primed; split
  · split_ifs <;> rfl
  · dsimp only; split_ifs <;> rfl
  · rfl

/-! ## The game with true secrets -/
theorem leaves_ite {Q : Type} {R : Q → Type} {A : α → Prop} {a : Prop} {_ : Decidable a} {p q : Prog Q R α} (hp : Leaves A p)
    (hq : Leaves A q) : Leaves A (ite a p q) := by split_ifs <;> assumption
theorem stores_round (a : Seat Λ) (r : Order Λ) : Leaves (fun u => u.2.1.isSome → u.2.2.round = 32) (a.step T N loads r) := by
  by_cases last : a.round = 31
  swap
  · exact leaves_mono (step_shape a r last) fun u s => by cases s <;> nofun
  rcases r with _ | ⟨p, s, t⟩
  · unfold Seat.step; dsimp only; rw [if_pos (by omega)]; nofun
  rcases q : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) with _ | next
  · rw [step_none _ _ q]; nofun
  rw [step_some _ _ q]
  refine leaves_seq (leaves_all _) fun ok _ => leaves_ite nofun (leaves_seq (leaves_all _) fun _ _ => leaves_seq (leaves_all _) fun _ _ => ?_)
  unfold Keygen.Links.Counts.finish; dsimp only
  rw [if_pos last]
  exact leaves_ite nofun (leaves_map (leaves_all _) fun _ _ _ => rfl)
theorem middle_eq (k : Desk Λ) (i r) (c : Desk Λ) : RoundsBack.middle (T := T) (N := N) (F := F) h loads Pb d b o e y S (.inl (.order i r)) k =
    up T N F Pb (if i ∈ honest N k.fallen ∧ i ≠ h then primed y k i r else pure ()) >>= fun _ =>
      up T N F Pb (midOrder T N h loads ⟨d, b, o, c⟩ (y h).1 e S i r (k, k.fallen, none)) >>= fun u =>
        (fun _ => post T h y i (u.1, u.2.1)) <$> flush T N F u.2.2.2 := by
  rw [RoundsBack.middle, middle_order]
  by_cases hi : i ∈ honest N k.fallen
  swap
  · rw [if_pos hi, if_pos hi, if_neg fun a => hi a.1]; rfl
  have rest : (k.step T N h loads e (relay T N F Pb) S i (k.seats i) r >>= fun z => (match z.1, z.2.1 with
      | some m, some p => if k.handle.isSome then pure (some m, z.2.2) else do
        let keys ← k.keys N h e (relay T N F Pb); let v := (k.seats i).view
        let x ← RoundsBack.spread T N (relay T N F Pb) k (· ≠ h) fun j => coefficientElement fun n => v.opened (.ok n) + (k.seats j).points.1 n
        let x (j : Party) := x j + if j ∈ honest N k.fallen then 0 else
          coefficientElement (Keygen.Whole.through T N h (k.seats h).draw.dealt k.vault.given j).1
        RoundsBack.lower N (call (Sum.inl (Sum.inl (Sum.inr (Back.settle d.made b v (Back.totalOf d v) x keys (some p.handle))))))
        pure (some m, { z.2.2 with handle := p.handle })
      | some m, none =>
        let g := exacted T (y i).1 (z.2.2.seats i) m
        let m := g.2
        let k' := { z.2.2 with seats := update z.2.2.seats i g.1 }
        if i ≠ h then pure (some m, k') else do
        let x ← if (k.seats i).round = 30 then searched N h (z.2.2.seats i) else pure k'.commits
        if (k.seats i).round = 30 then opening h (z.2.2.seats i) ((k.seats i).view.check (k.seats i).held + k'.vault.pad)
        pure (some (if (z.2.2.seats i).round = 23 then { m with padded := m.padded + Keygen.Links.used 23 o } else m),
          { k' with commits := x, dealt := k'.dealt || (z.2.2.seats i).round = 24 })
      | none, _ => pure (none, z.2.2) : RoundsBack.Lower Λ T N F _)) =
      up T N F Pb (((k.seats i).step T N loads r).serve (guarded N h call k.fallen e S) k.vault >>= fun u =>
        midTail T N h ⟨d, b, o, c⟩ (y h).1 e k k.fallen none i (settle N h k i r u)) >>= fun u =>
        (fun _ => post T h y i (u.1, u.2.1)) <$> flush T N F u.2.2.2 := by
    rw [← step_via, step_eq, via_map, bind_map_left, up, via_bind, LawfulMonad.bind_assoc]
    refine bind_along (Keygen.Links.Trim.leaves_via (Keygen.Links.Trim.leaves_serve (stores_round (k.seats i) r) _ _) _) fun u round => ?_
    have fact : (settle N h k i r u).2.1.isSome → ((settle N h k i r u).2.2.seats i).round = 32 := by
      unfold settle; split_ifs
      · nofun
      all_goals exact fun a => by dsimp only; rw [update_self]; exact round a
    generalize settle N h k i r u = z at fact
    obtain ⟨_ | m, _ | p, k'⟩ := z
    · rfl
    · rfl
    · dsimp only [midTail]
      by_cases q : i = h
      · subst q
        rw [if_neg (not_not.2 rfl), if_neg (not_not.2 rfl)]
        split_ifs <;> simp only [via_bind, via_pure, searched_via, opening, note_via, LawfulMonad.bind_assoc, pure_bind, flush, Option.elim_none,
          map_pure, post, if_true] <;> rfl
      · rw [if_pos q, if_pos q]; simp only [via_pure, pure_bind, flush, Option.elim_none, map_pure, post, if_neg q]
    · have same (g : Option Digest) : post T h y i (some m, { k' with handle := g }) = (some m, { k' with handle := g }) := by
        have := fact rfl
        dsimp only at this
        simp only [post, exacted, this, Nat.reduceEqDiff, if_false, ite_self, update_eq_self]
      dsimp only [midTail]
      split_ifs
      · exact congrArg pure (same k'.handle).symm
      · simp only [via_bind, via_pure, keys_via, spread_via, LawfulMonad.bind_assoc, pure_bind, flush, Option.elim_some, same]
        rfl
  rw [if_neg (not_not.2 hi), if_neg (not_not.2 hi), ← rest]
  by_cases q : i = h
  · rw [if_neg (not_not.2 q), if_neg fun a => a.2 q]; rfl
  · rw [if_pos q, if_pos ⟨hi, q⟩, up, primed_via]; rfl

/-! ## The layer -/
/-- The calls of an order other than the change. -/
def Soft : (Solo.Call T N F ⊕ Names) ⊕ Note Λ → Prop
  | .inl (.inl (.move (.oracle _))) | .inl (.inl (.stream _)) | .inl (.inl (.reply _)) | .inl (.inl (.list _)) | .inr _ => True
  | _ => False
/-- A program whose last call may be the change. -/
def Last : Under T N F Λ α → Prop
  | .ret _ => True
  | .draw _ k => ∀ a, Last (k a)
  | .ask x k => Soft x ∧ (∀ a, Last (k a)) ∨ (∃ z, x = .inl (.inl (.change z))) ∧ ∀ a, ∃ r, k a = .ret r
theorem Last.seq {β : Type} {p : Under T N F Λ β} {f : β → Under T N F Λ α} (hp : Calm Soft p) (hf : ∀ a, Last (f a)) : Last (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact fun a => ih a (hp a)
  | ask x k ih => exact .inl ⟨hp.1, fun a => ih a (hp.2 a)⟩
theorem Last.ite {a : Prop} {_ : Decidable a} {p q : Under T N F Λ α} (hp : Last p) (hq : Last q) : Last (ite a p q) := by
  split_ifs <;> assumption
theorem soft_lift (p : Base Λ α) : Calm Soft (p.via (lift (toSolo T N F))) :=
  calm_via (fun z => by rcases z with (z | z) | z <;> exact ⟨trivial, fun _ => trivial⟩) p
theorem last_order (k : Desk Λ) (i r) : Last (serving Λ T N h loads F e false (.inl (.order i r)) k) := by
  have one (x) (s : Soft (T := T) (N := N) (F := F) (Λ := Λ) x) : Calm Soft (call x : Under T N F Λ _) := ⟨s, fun _ => trivial⟩
  rw [serving]
  split_ifs
  swap; · trivial
  rw [ordered_eq]
  refine .seq ?_ fun u => ?_
  · unfold early; split
    exacts [calm_ite (calm_map _ (one _ trivial)) trivial, trivial]
  refine .ite trivial ?_
  refine .seq (calm_ite (calm_map _ (one _ trivial)) trivial) fun _ => .seq (by rw [← step_via]; exact soft_lift _) fun z => ?_
  unfold simTail
  dsimp only
  split
  · split_ifs
    · trivial
    · exact .seq (by rw [← keys_via]; exact soft_lift _) fun _ => .inr ⟨⟨_, rfl⟩, fun _ => ⟨_, rfl⟩⟩
  · split_ifs
    · trivial
    rw [own_eq]
    refine .seq (calm_ite (by rw [← searched_via (toSolo T N F)]; exact soft_lift _) trivial) fun _ => .seq ?_ fun m => ?_
    · cases u; exacts [one _ trivial, trivial]
    · cases m
      · trivial
      · exact .seq (calm_ite (one _ trivial) trivial) fun _ => trivial
  · trivial
variable (h Pb d b o) in
/-- The host of posed. -/
abbrev lone : (x : (Solo.Call T N F ⊕ Names) ⊕ Note Λ) → Back.Lone →
    RoundsBack.Lower Λ T N F (Two (Tamper.Named (Solo.Call.Ans T N F) Names) (Note.Ans Λ) x × Back.Lone)
  | .inl z, l => RoundsBack.lower N (Back.alone T N h F Pb d.made b d.whole o (Back.totalOf d) z l)
  | .inr n, l => (·, l) <$> note n
variable (h) in
abbrev naming (k : Desk Λ) : (x : (Solo.Call T N F ⊕ Names) ⊕ Note Λ) → Under T N F Λ (Two (Tamper.Named (Solo.Call.Ans T N F) Names) (Note.Ans Λ) x)
  | .inl (.inl (.change z)) => do solo' T N F (.change { z with shares := ← RoundsBack.spread T N (toSolo T N F) k (· ≠ h) z.shares })
  | z => call z
theorem lone_lift (p : Base Λ α) (l : Back.Lone) : (p.via (lift (toSolo T N F))).serve (lone h Pb d b o) l = (·, l) <$> up T N F Pb p := by
  rw [serve_via]
  refine Eq.trans (congrArg (Prog.serve · p l) (funext₂ fun z l => ?_)) (serve_still (lift (relay T N F Pb)) p l)
  obtain ⟨n, s, C⟩ := l
  rcases z with (z | z) | z
  · exact (serve_call ..).trans (via_map ..)
  · exact (serve_call ..).trans (via_map ..)
  · exact serve_call ..
theorem last_eq (k : Desk Λ) {p : Under T N F Λ α} (hp : Last p) (n z C) : (p.via (naming h k)).serve (lone h Pb d b o) (n, z, C) =
    up T N F Pb (p.serve (lifted T N h F ⟨d, b, o, k⟩) (n, 0, z, C, none)) >>= fun u =>
      (fun _ => (u.1, u.2.1, u.2.2.2.1, u.2.2.2.2.1)) <$> flush T N F u.2.2.2.2.2 := by
  induction p generalizing n z C with
  | ret a => rfl
  | draw l f ih => exact congrArg (Prog.draw l) (funext fun a => ih a (hp a) n z C)
  | ask x f ih =>
    rw [Prog.ask_eq, via_bind, serve_seq, serve_seq, via_call, serve_call, up, via_bind, LawfulMonad.bind_assoc]
    rcases hp with ⟨soft, rest⟩ | ⟨⟨x, rfl⟩, rest⟩
    · obtain ⟨β, μ, φ, e₁, e₂⟩ : ∃ (β : Type) (μ : Base Λ β) (φ : β → _ × Back.Lone),
          (naming h k x).serve (lone h Pb d b o) (n, z, C) = φ <$> up T N F Pb μ ∧ lifted T N h F ⟨d, b, o, k⟩ x (n, 0, z, C, none) =
            (fun a => ((φ a).1, (φ a).2.1, 0, (φ a).2.2.1, (φ a).2.2.2, none)) <$> μ := by
        rcases x with (((x | _ | _ | _) | x | x | x | _ | _) | _) | x <;> try exact soft.elim
        · exact ⟨_, call (Sum.inl (Sum.inl x)), (·, n, z, C), lone_lift (call (Sum.inl (Sum.inl x))) _, rfl⟩
        · exact ⟨_, call (Sum.inl (Sum.inr x)), (·, n, z, C), lone_lift (call (Sum.inl (Sum.inr x))) _, rfl⟩
        · refine ⟨_, onOver Λ (z.step T N h C x), fun y => (y.1.map (Back.Gather.shifted o y.2.round), n, y.2, C),
            (serve_call ..).trans ((via_map ..).trans (congrArg _ ?_)), rfl⟩
          rw [up, onOver, via_via, via_via]
          exact congrArg (Prog.via · _) (funext fun u => (via_call (lift (relay T N F Pb)) (.inl u)).symm)
        · exact ⟨_, pure (), fun _ => (z.list x, n, z, C), rfl, rfl⟩
        · exact ⟨_, note x, (·, n, z, C), serve_call .., rfl⟩
      rw [e₁, e₂, via_map, bind_map_left, bind_map_left, up]
      exact congrArg _ (funext fun a => ih _ (rest _) ..)
    · obtain ⟨a, ha⟩ := rest ()
      erw [naming, serve_seq, ← spread_via (toSolo T N F), lone_lift, lifted, via_map, bind_map_left, bind_map_left, LawfulMonad.bind_assoc, up]
      refine congrArg _ (funext fun s => ?_)
      have ha' (u) : f u = .ret a := ha
      simp only [ha']
      erw [serve_call, show lone h Pb d b o (.inl (.inl (.change { x with shares := s }))) (n, z, C) = RoundsBack.lower N
        (Back.alone T N h F Pb d.made b d.whole o (Back.totalOf d) (.inl (.change { x with shares := s })) (n, z, C)) from rfl, Back.alone]
      dsimp only
      split_ifs <;> rfl
theorem posed_lone (x) (u : Desk Λ × Back.Lone) : posed (T := T) (N := N) (F := F) h loads Pb d b o e y x u =
    (fun r => (r.1.1, r.1.2, r.2)) <$> (priming T N loads F Λ h e y x u.1).serve (lone h Pb d b o) u.2 :=
  congrArg (fun H => _ <$> Prog.serve H _ _) (funext₂ fun x _ => by cases x <;> rfl)
/-- A call that is no order passes the layer of Wired alone. -/
theorem priming_other (x) (a : ∀ i r, x ≠ .inl (.order i r)) (k : Desk Λ) :
    priming T N loads F Λ h e y x k = (serving Λ T N h loads F e false x k).via (naming h k) := by
  have tail {H} (e₁ : H = naming h k) : ((serving Λ T N h loads F e false x k).via H >>= fun r => pure r) =
      (serving Λ T N h loads F e false x k).via (naming h k) := by subst e₁; exact bind_pure ..
  rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> first
    | exact absurd rfl (a _ _) | exact tail (funext fun x => by rcases x with ((_ | _ | _ | _ | _ | _) | _) | _ <;> rfl)
theorem posed_eq (k : Desk Λ) (i r n z C) : posed (T := T) (N := N) (F := F) h loads Pb d b o e y (.inl (.order i r)) (k, n, z, C) =
    up T N F Pb (if i ∈ honest N k.fallen ∧ i ≠ h then primed y k i r else pure ()) >>= fun _ =>
      up T N F Pb ((serving Λ T N h loads F e false (.inl (.order i r)) k).serve (lifted T N h F ⟨d, b, o, k⟩) (n, 0, z, C, none)) >>= fun u =>
        (fun _ => let v := post T h y i u.1; (v.1, v.2, u.2.1, u.2.2.2.1, u.2.2.2.2.1)) <$> flush T N F u.2.2.2.2.2 := by
  have first : (if i ∈ honest N k.fallen ∧ i ≠ h then primed y k i r else pure () : Under T N F Λ _).serve (lone h Pb d b o) (n, z, C) =
      (·, n, z, C) <$> up T N F Pb (if i ∈ honest N k.fallen ∧ i ≠ h then primed y k i r else pure ()) := by
    rw [← lone_lift]
    split_ifs
    · rw [primed_via]
    · rfl
  have shape : priming T N loads F Λ h e y (.inl (.order i r)) k = (if i ∈ honest N k.fallen ∧ i ≠ h then primed y k i r else pure ()) >>= fun _ =>
      post T h y i <$> (serving Λ T N h loads F e false (.inl (.order i r)) k).via (naming h k) := by
    unfold priming
    dsimp only
    have tail {H φ} (e₁ : H = naming h k) (e₂ : φ = post T h y i) : ((serving Λ T N h loads F e false (.inl (.order i r)) k).via H >>= fun r => pure (φ r)) =
        post T h y i <$> (serving Λ T N h loads F e false (.inl (.order i r)) k).via (naming h k) := by subst e₁ e₂; exact bind_pure_comp ..
    split_ifs
    · exact congrArg _ (funext fun _ => tail (funext fun x => by rcases x with ((_ | _ | _ | _ | _ | _) | _) | _ <;> rfl)
        (funext fun u => by obtain ⟨_ | _, _⟩ := u <;> rfl))
    · exact tail (funext fun x => by rcases x with ((_ | _ | _ | _ | _ | _) | _) | _ <;> rfl) (funext fun u => by obtain ⟨_ | _, _⟩ := u <;> rfl)
  rw [posed_lone, shape]
  erw [serve_seq, first, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun _ => ?_)
  erw [serve_map, last_eq k (last_order k i r), Functor.map_map, _root_.map_bind]
  exact congrArg _ (funext fun u => Functor.map_map ..)
end Graupel.Adaptive.Keygen.Wire.Hide.Veil
