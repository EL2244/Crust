import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Plan
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.TransferStill
import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Still
import Refine.MoulinHelpedSealed.Keys.Proof.TransferStep
/-! # One step of a machine keeps the mirror -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes (Feed Word block Setting Point Proc Want Steps Source faceOf printed)
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem (Purse decaps encaps)
open MoulinHelped.Sessions (types Shares)
open Refine.Helped (Tables Rest upper slice Laid Formed part ShareIs)
open Moulin.Proof.Box (Ora)
open MoulinHelped.Sessions (Still)
variable {G : Setup} {α : Type}
namespace Machine
variable (M : Machine G) {At : Wallet G → moulin_helped.sealed.KeyGen → Bool → Held G → Prop} {Mv : Wallet G → moulin_helped.sealed.Reshare → Bool → Held G → Prop} {b b' : Wallet G}
/-- The order that a command or a bid gives. -/
def ordered (l : Making.Kept) (x : Command (types G Unit) ⊕ Bid) : Command (types G Unit) ⊕ Order G := x.map id (M.order l)
theorem step_bind {β : Type} (b : Wallet G) (p : Acts G α) (f : α → Acts G β) : M.runs b (p >>= f) = M.runs (M.runs b p).2 (f (M.runs b p).1) := by
  have sb {Q Q' σ γ δ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (u : Prog Q R γ) (g : γ → Prog Q R δ) (s) :
      (u >>= g).serve h s = u.serve h s >>= fun r => (g r.1).serve h r.2 := Law.serve_bind ..
  unfold runs
  rw [Hop.via_bind, sb, sb, Hop.eval_bind]
variable {M}
theorem Mirrors.update {d : Bench G} {d' : Desk G} (h : M.Mirrors b At Mv d d') (p : ℕ) {s a} (u : Option.Rel (M.Seated b At Mv) s a) (q) :
    Option.Rel (M.Seated b At Mv) (update d.procs p s q) (update d'.procs p a q) := by
  by_cases e : q = p
  · subst e; simpa only [update_self] using u
  · simpa only [update_of_ne e] using h.procs q
theorem Mirrors.lasts (wp : WishPart) (l₁ : Lasts At) (l₂ : Lasts Mv) (g : Grows b b') {d : Bench G} {d' : Desk G} (h : M.Mirrors b At Mv d d') : M.Mirrors b' At Mv d d' := by
  have w (κ) (o : M.Owns b κ) := (wp G M b).2.2.2.1 b' κ g o
  refine ⟨h.armed, h.shares.imp fun x y s => ?_, fun q => ?_⟩
  · obtain ⟨o, -, un⟩ := w _ s.owns
    exact ⟨s.key, s.named, s.points, o, s.listed, un _ _ _ ▸ s.good, s.inside, un _ _ _ ▸ s.share⟩
  · have := h.procs q
    generalize d.procs q = s at this; generalize d'.procs q = a at this
    rcases this with @⟨s, a, u⟩ | _
    swap; · exact .none
    refine .some ?_
    cases s with
    | making => exact ⟨u.1, u.2.1, u.2.2.1, l₁ _ _ _ _ _ g u.2.2.2⟩
    | moving => exact ⟨u.1, u.2.1, u.2.2.1, l₂ _ _ _ _ _ g u.2.2.2⟩
    | «using» e =>
      refine u.imp id fun ⟨S, key, K, nm, z, a₁, a₂, a₃, a₅, a₄⟩ => ⟨S, key, K, nm, z, a₁, (w _ a₂).1, a₃, a₅, ?_⟩
      rw [(w _ a₂).2.2]; exact a₄
/-- The desk after the step o of the process a. -/
def given (i : Party G) (d : Desk G) (p : ℕ) (a : Held G) : Result G → Said G × Desk G
  | none => ({}, d)
  | some (w, c, y) => ({ word := w, mark := if c.proc.depth = 0 then none else some (c.proc.t, c.proc.rid, a.proc.age), stored := y.map (·.1)
                         «name» := y.elim [] fun _ => List.ofFn c.proc.th, about := y.elim [] fun _ => listing c.proc.t c.about i },
      { d with named := d.named ++ (y.map (List.ofFn c.proc.th, ·)).toList
               procs := update d.procs p (some { c with proc.age := if c.proc.depth = 0 then 0 else a.proc.age + 1 }) })
theorem runs_feed (b : Wallet G) (d : Desk G) {p a} (h : d.procs p = some a) (y) : M.runs b (d.step M.i M.W (.inr (.feed p y))) =
    let z := M.steps b d.armed a y; let u := given M.i d p a z.1
    (({ u.1 with word := printed M.i (formOf M.W) (u.2.face p y) (u.2.byPlace M.i p u.1.word) },
      if a.falls M.i M.W (M.runs b (a.reads M.i M.W y)).1 u.1.word then u.2.erase p else u.2), z.2) := by
  simp only [Desk.step, Desk.give, h, Option.elim_some, Option.any_some, steps, step_bind]
  generalize M.runs (M.runs b (a.reads M.i M.W y)).2 (a.take M.i M.W d.armed (M.runs b (a.reads M.i M.W y)).1) = z
  obtain ⟨_ | ⟨w, c, r⟩, u⟩ := z <;> rfl
/-- The input that a process reads is the same under the wallet that its step leaves. -/
theorem reads_same (wp : WishPart) (b : Wallet G) (armed) (a : Held G) (y) :
    (M.runs b (a.reads M.i M.W y)).1 = Hop.eval (M.asks (M.steps b armed a y).2) (a.reads M.i M.W y) := by
  by_cases c : a.proc.t matches .batch ..
  · rw [(wp G M b).2.2.2.2 armed a y (.inl (by revert c; cases a.proc.t <;> simp)), (wp G M b).1 _ _ (hush_reads ..).both.1 (hush_reads ..).both.2]
  · have : ∃ g, a.reads M.i M.W y = pure g := by unfold Seat.reads; dsimp only; rw [if_neg (by revert c; cases a.proc.t <;> simp)]; exact ⟨_, rfl⟩
    obtain ⟨g, e⟩ := this
    rw [e]; rfl
theorem three_length {y report : Bytes} {u : Dig} (a : y.length < 2 ^ 58) (c : report.length < 2 ^ 58) : (encode [y, 255 :: List.ofFn u, report]).length < 2 ^ 60 := by
  have l (n : ℕ) (h : n < 2 ^ 58) : (8 * n).log2 < 64 := by
    rcases eq_or_ne (8 * n) 0 with z | z
    · rw [z]; decide
    · exact (Nat.log2_lt z).2 (by omega)
  have := l _ a; have := l _ c; have := l 65 (by norm_num)
  simp [encode_form, le]; omega
theorem step_mirrors (wp : WishPart) (l₁ : Lasts At) (l₂ : Lasts Mv) (hO : ∀ k ∈ [0, 1, 3], M.Opens At Mv k) (hF : ∀ k ∈ [0, 1, 3], M.Feeds At Mv k) {d : Bench G} {d' : Desk G}
    (kp : M.Keeps b) (h : M.Mirrors b At Mv d d') (x : Command (types G Unit) ⊕ Bid) (short : Short x) :
    let z := M.runs b (d'.step M.i M.W (M.ordered (shelf d) x)); Once z.2 →
    ∃ w, step M.X M.pk M.i (M.seeds M.i) M.hedge d x = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 At Mv w.2 z.1.2 ∧ shelf w.2 = (shelf d).after w.1 := by
  intro z one
  have nil : shelf d = (shelf d).after ({} : Said G) := (List.append_nil _).symm
  rcases x with c | y
  · cases c with
    | sign r => exact ⟨_, rfl, rfl, ⟨congrArg (r :: ·) h.armed, h.shares, h.procs⟩, nil⟩
    | _ => exact ⟨_, rfl, rfl, h, nil⟩
  have fed {p u} (o : M.order (shelf d) y = .feed p u) (none' : d.procs p = none → step M.X M.pk M.i (M.seeds M.i) M.hedge d (.inr y) = some ({}, d))
      (some' : ∀ s a, d.procs p = some s → M.Seated b At Mv s a → Once (M.steps b d.armed a u).2 →
        M.Agrees (M.steps b d.armed a u).2 At Mv d p a u (step M.X M.pk M.i (M.seeds M.i) M.hedge d (.inr y)) (M.steps b d.armed a u).1) :
      ∃ w, step M.X M.pk M.i (M.seeds M.i) M.hedge d (.inr y) = some w ∧ w.1 = z.1.1 ∧ M.Mirrors z.2 At Mv w.2 z.1.2 ∧ shelf w.2 = (shelf d).after w.1 := by
    have ez : z = M.runs b (d'.step M.i M.W (.inr (.feed p u))) := congrArg (fun o => M.runs b (d'.step M.i M.W (.inr o))) o
    have v := h.procs p
    rcases hs : d.procs p with _ | s <;> rcases ha : d'.procs p with _ | a <;> rw [hs, ha] at v <;> cases v
    · have e : z = (({}, d'), b) := by rw [ez]; simp only [Desk.step, Desk.give, ha]; rfl
      rw [e]; exact ⟨({}, d), none' hs, rfl, h, nil⟩
    rename_i v
    have e : z = _ := ez.trans (runs_feed b d' ha u)
    rw [e] at one ⊢
    rw [← h.armed, reads_same wp b d.armed] at one ⊢
    have A := some' s a hs v one
    have g : Grows b (M.steps b d.armed a u).2 := ((wp G M b).2.1 _ _).2
    have h' := h.lasts wp l₁ l₂ g
    generalize M.steps b d.armed a u = o at A h' ⊢
    obtain ⟨_ | ⟨w, c, r⟩, v⟩ := o
    · obtain ⟨s', e', v', nf⟩ := A
      refine ⟨_, e', rfl, ?_, nil⟩
      have this : M.Mirrors v At Mv { d with procs := update d.procs p (some s') } d' := ⟨h.armed, h'.shares, fun q => by
        have := h'.update p (s := some s') (.some v') q
        rwa [← ha, update_eq_self] at this⟩
      dsimp only [given]; split_ifs with c
      · have dead : a.proc.live = false := by by_contra l; exact nf (by simpa using l) c
        have e : d'.erase p = d' := by
          unfold Desk.erase; rw [ha]
          have : ({ a with proc.live := false } : Held G) = a := by
            obtain ⟨⟨⟩, _, _, _, _⟩ := a; cases dead; rfl
          rw [Option.map_some, this, ← ha, update_eq_self]
        rwa [e]
      · exact this
    · obtain ⟨s', new, e', v', f, ab⟩ := A
      refine ⟨_, e', ?_, ?_, ?_⟩
      · cases w <;> simp only [given, Desk.face, Desk.byPlace, placing, update_self] <;> rfl
      · have sh := List.rel_append h'.shares (show List.Forall₂ (M.Holds v) new (r.map (List.ofFn c.proc.th, ·)).toList by cases r <;> exact f)
        have up := h'.update p (s := some s') (.some v')
        dsimp only [given]
        cases u' : a.falls M.i M.W (Hop.eval (M.asks v) (a.reads M.i M.W u)) w <;> rw [u'] at up
        · rw [if_neg nofun]
          exact ⟨h.armed, sh, by simpa only [Bool.not_false, Bool.and_true] using up⟩
        · rw [if_pos rfl]
          refine ⟨h.armed, sh, ?_⟩
          simp only [Desk.erase, update_self, update_idem, Option.map_some]
          simpa only [Bool.not_true, Bool.and_false] using up
      rw [shelf, List.map_append]
      refine congrArg (shelf d ++ ·) ?_
      rcases r with _ | r
      · cases f; rfl
      · obtain _ | ⟨f, ⟨⟩⟩ := f
        exact congrArg (· :: []) (Prod.ext f.named.symm (Prod.ext f.key.symm (ab _ List.mem_cons_self)))
  have kinds (s : Seat G) : s.kind ∈ [0, 1, 3] := by cases s <;> simp [Seat.kind]
  cases y with
  | «open» p task period seed joins old new =>
    obtain ⟨w, a₁, a₂, a₃, a₄, a₅⟩ := hO _ (by unfold kindOf; split_ifs <;> simp) b d d' p task period seed joins old new short rfl kp h one
    exact ⟨w, a₁, a₂, a₃, by rw [Kept.after, a₅, shelf, a₄]; exact (List.append_nil _).symm⟩
  | copy p p' =>
    refine ⟨_, rfl, rfl, ?_, by dsimp only; split <;> exact nil⟩
    show M.Mirrors b At Mv (if _ then _ else _) (if _ then _ else _)
    have := h.procs p'
    by_cases c : d.procs p' = none
    · rw [c] at this
      rw [if_pos c, if_pos (by generalize d'.procs p' = o at this; cases this; rfl)]
      exact ⟨h.armed, h.shares, h.update p' (h.procs p)⟩
    · rw [if_neg c, if_neg fun e => by rw [e] at this; generalize d.procs p' = o at this c; cases this; exact c rfl]
      exact h
  | feed p y =>
    by_cases pl : Plain y
    · refine fed (p := p) (u := y) ?_ (fun e => by simp only [step, e]; rfl) fun s a hs v o => ?_
      · cases y <;> first | rfl | exact if_neg (pl _ _ rfl)
      · simp only [step, hs, Option.elim_some]; exact (hF _ (kinds s)).1 b d p s a y short kp hs rfl (fun _ => pl) v o
    obtain ⟨k, u, rfl, three⟩ : ∃ k u, y = .sign k u ∧ ((decodeParts u).getD []).length = 3 := by simpa [Plain] using pl
    have e : z = (({}, d'), b) := by
      show M.runs b (d'.step M.i M.W (.inr (M.order (shelf d) (.feed p (.sign k u))))) = _
      rw [show M.order (shelf d) (.feed p (.sign k u)) = .copy p p from if_pos three, Desk.step, update_eq_self, ite_self]; rfl
    rw [e]
    have v := h.procs p
    rcases hs : d.procs p with _ | _ | _ | ⟨e, kept⟩ <;> simp only [step, hs, Option.elim_some, Option.elim_none]
    iterate 3 exact ⟨_, rfl, rfl, h, nil⟩
    rcases ha : d'.procs p with _ | a <;> rw [hs, ha] at v <;> cases v
    rename_i v
    obtain ⟨s', e', v'⟩ := ((hF 0 (by simp)).2 rfl b d p e kept a k hs v).1 u short three
    refine ⟨_, e', rfl, ⟨h.armed, h.shares, fun q => ?_⟩, nil⟩
    have := h.update p (s := some s') (.some v') q
    rwa [← ha, update_eq_self] at this
  | file p k report y =>
    refine fed (p := p) (u := .sign k (encode [y, 255 :: List.ofFn (M.X.hashOf "holds" [report]), report])) rfl (fun e => by simp only [step, e]; rfl) fun s a hs v o => ?_
    have sh : Short (G := G) (.inr (.feed p (.sign k (encode [y, 255 :: List.ofFn (M.X.hashOf "holds" [report]), report])))) := three_length short.2 short.1
    simp only [step, hs, Option.elim_some]
    rcases s with _ | _ | ⟨e, kept⟩
    exacts [(hF 1 (by simp)).1 b d p _ a _ sh kp hs rfl nofun v o, (hF 3 (by simp)).1 b d p _ a _ sh kp hs rfl nofun v o,
      ((hF 0 (by simp)).2 rfl b d p e kept a k hs v).2 report y short.1 short.2]
end Machine

theorem quiet_fn (f : Fun) : Still (fn (G := G) f) := ⟨fun _ => trivial⟩
theorem quiet_drawn (f h) : Still (drawnAt (G := G) f h) := by cases f; exacts [.ret _, (quiet_fn _).map _]
theorem quiet_ask {β : Type} (z : Making.Octet G) {k : Making.Octet.Ans G z → Making.Octets G β} (h : ∀ v, Still (k v)) : Still (.ask z k : Making.Octets G β) := ⟨fun v => (h v).1⟩
theorem quiet_value (pk : Party G → Bytes) (x : Spot G) : Still (value pk x) := by
  have other : Still ((input pk x).elim (.ask (.inr (.inr (.inl x))) .ret) fun f => (fun y => cutSpot x (Sealed.OnBytes.bytesOf f y)) <$> fn f : Making.Octets G x.Ans) := by
    cases input pk x
    exacts [⟨fun _ => trivial⟩, (quiet_fn _).map _]
  cases x with
  | streams => exact quiet_ask _ fun _ => (Calm.still_mapM (fun u => ((quiet_drawn ..).map _).bind fun _ => (quiet_drawn ..).map _) _).bind fun _ => .ret _
  | keyed k u =>
    cases u with
    | pad => exact quiet_ask _ fun _ => (quiet_drawn ..).bind fun _ => (quiet_drawn ..).bind fun _ => .ret _
    | _ => exact other
  | dither =>
    rw [Making.value]; split_ifs
    exacts [.each fun _ => quiet_fn _, ⟨fun _ => trivial⟩]
  | _ => exact other
theorem quiet_more (pk : Party G → Bytes) (top) (x : More G) : Still (valueMore pk top x) := by
  have other : Still ((further pk top x).elim (.ask (.inr (.inr (.inr x))) .ret) fun f => (fun y => cutMore x (Sealed.OnBytes.bytesOf f y)) <$> fn f : Making.Octets G x.Ans) := by
    cases further pk top x
    exacts [⟨fun _ => trivial⟩, (quiet_fn _).map _]
  cases x with
  | wide => exact .each fun _ => quiet_fn _
  | _ => exact other
theorem quiet_oracle (pk : Party G → Bytes) (top) (z : Oracle G) : Still (Making.oracle pk top z) := by
  rcases z with (z | x) | x
  exacts [⟨fun _ => trivial⟩, quiet_value .., quiet_more ..]
theorem quiet_noting (pk : Party G → Bytes) (z : Oracle G) (l) : Still (Making.serve pk z l) := by
  rcases z with z | x
  · exact (quiet_oracle ..).map _
  cases x with
  | context | cohort =>
    rw [Making.serve]; split_ifs
    exacts [(quiet_fn _).map _, (quiet_more ..).map _]
  | _ => exact (quiet_oracle ..).map _
theorem quiet_real (i : Party G) (spare hedge) (x : Wish G) : Still (Wish.real i spare hedge x) := by
  have a (x : Spot G) : Still (point x) := ⟨fun _ => trivial⟩
  have m (x : More G) : Still (more x) := ⟨fun _ => trivial⟩
  have k (x : Sealed.OnBytes.ChosenMoves.Kem G) : Still (kem x) := ⟨fun _ => trivial⟩
  have key (j h) : Still (Sealed.OnBytes.ChosenMoves.keyOf i spare j h) := by
    cases h
    · exact .ret _
    rw [Sealed.OnBytes.ChosenMoves.keyOf]; split_ifs
    exacts [(m _).bind fun _ => (k _).bind fun _ => (m _).bind fun _ => .ret _, (k _).bind fun _ => (m _).bind fun _ => (k _).bind fun _ => (m _).bind fun _ => .ret _]
  have sec (s) : Still (secretOf i hedge s) := (a _).bind fun _ => a _
  cases x with
  | old κ x =>
    refine (Calm.still_mapM (fun j => (key j (κ j)).map _) _).bind fun _ => (MoulinHelpedSealed.still_real _ _ _ x).via fun z => ?_
    rcases z with z | z
    exacts [⟨fun _ => trivial⟩, (a _).map _]
  | cts => exact a _
  | send => exact (sec _).bind fun _ => (m _).bind fun _ => by split_ifs; exacts [.ret _, k _]
  | flow => exact (key ..).bind fun _ => (a _).bind fun _ => (a _).bind fun _ => (a _).bind fun _ => .ret _
  | wide => exact (sec _).bind fun _ => (a _).bind fun _ => (m _).bind fun _ => (m _).map _
  | context | cohort => exact m _
theorem quiet_use (K : MoulinHelped.Kem) (i : Party G) (x b) : Still (Purse.use K i x b) := by
  rcases x with z | _ | _
  exacts [⟨fun _ => trivial⟩, .ret _, .ret _]
theorem quiet_order (pk : Party G → Bytes) (K i l b) : Still (Making.order pk K i l b) := by
  cases b with
  | «open» p task period seed joins old new =>
    have key (k) : Still (Making.keyHash (G := G) k) := Still.bind (p := (.ask (.inl (.a _)) .ret : Making.Octets G Mat)) ⟨fun _ => trivial⟩ fun _ =>
      (quiet_fn _).bind fun _ => (quiet_fn _).map _
    rw [Making.order]; unfold startOn
    refine (quiet_fn _).bind fun _ => (quiet_fn _).bind fun _ => ?_
    dsimp only
    repeat' first | exact .ret _ | exact (key _).map _ | split
  | feed p y => cases y <;> exact .ret _
  | file => exact (quiet_fn _).map _
  | _ => exact .ret _
end Refine.MoulinHelpedSealed.ChosenMoves
