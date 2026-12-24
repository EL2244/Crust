import Block.Proof.Second.Steps
import Block.Sets.Statement
import Block.Sets.Proof.Second.Sessions
import Common.Tools.Prog
/-! # The steps of an attempt, and all steps, are safe -/
noncomputable section
namespace Block.Sets.Middle.OnCore
open Block.Middle Block.Middle.OnCore
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function
open IdealSigner (Oracle)
open MoulinTracked.Signer (noise lines18)
set_option linter.unusedSectionVars false
attribute [local instance] lines18
variable [U : Rules]
variable {g : Table} {bad : ℕ → Prop} {Q : Caps} {J J' : Joint} {s : Said} {i n : ℕ} {m : Machine} {cmd : ℕ → Command τ → Prop} {α β : Type}

theorem Safe.via {P : β → Joint → Prop} {q : Prog Oracle Oracle.Answer α} (h : NoDraw q) {k : α → Party β}
    (hk : Safe g bad Q s i P (k (Hop.eval g q)) J) : Safe g bad Q s i P (q.via ora >>= k) J := by
  induction q with
  | ret a => exact hk
  | draw p f ih => exact h.elim
  | ask z f ih => exact ih _ (h _) hk
theorem Safe.oracle {P : β → Joint → Prop} {z} {k : _ → Party β} (hk : Safe g bad Q s i P (k (g z)) J) : Safe g bad Q s i P (ora z >>= k) J := hk
theorem Safe.mu {P : β → Joint → Prop} {pk : PK} {msg} {k : Bytes → Party β}
    (hk : Safe g bad Q s i P (k (take 64 (g (.hash (take 64 (g (.hash pk.encode)) ++ msg))))) J) :
    Safe g bad Q s i P (digest (ora <| .hash ·) pk msg >>= k) J := hk
theorem pick_via (sid A mu w) : pick sid (ora <| .hash ·) A mu w =
    Prog.via ora (pick sid (fun x => (call (Oracle.hash x) : Prog Oracle Oracle.Answer _)) A mu w) := by
  unfold pick BlockSigner.pick
  generalize BlockSigner.moved U.D U.R (fileOf sid) A w = p
  split_ifs
  · rfl
  · simp only [via_bind, via_each, via_map, via_call, via_pure]
attribute [local irreducible] pick in
theorem Safe.picked {P : β → Joint → Prop} {sid : ℕ} {key : Key} {msg w} {k : Option Pick → Party β} (hk : Safe g bad Q s i P (k (pickAt g sid key msg w)) J) :
    Safe g bad Q s i P (pick sid (ora <| .hash ·) (g (.expandA key.1))
      (take 64 (g (.hash (take 64 (g (.hash (PK.encode ⟨key.1, g (.expandA key.1), key.2⟩))) ++ msg)))) w >>= k) J := by
  rw [pick_via]; exact Safe.via (noDraw_pick ..) hk

attribute [local irreducible] pick pickAt vCoef vConst unpack digest in
theorem Safe.openV {P : β → Joint → Prop} {sid : ℕ} {x : Attempt} {first d} {key : Key} {msg W} {k : Option (Pick × Fp) → Party β}
    (hk : ∀ r : Option (Pick × Fp), r.isSome = (pickAt g sid key msg (unpack W + x.pub)).isSome → Safe g bad Q s i P (k r) J) :
    Safe g bad Q s i P (digest (ora <| .hash ·) ⟨key.1, g (.expandA key.1), key.2⟩ msg >>= fun mu =>
      Sets.openV sid x first (ora <| .hash ·) d (g (.expandA key.1)) mu W >>= k) J := by
  refine Safe.mu ?_
  rw [Sets.openV, LawfulMonad.bind_assoc]
  refine Safe.picked (key := key) (hk _ ?_)
  cases pickAt g sid key msg _ <;> rfl
theorem assemble_via (sid pk msg p w y Z) : assemble sid (ora <| .hash ·) pk msg p w y Z =
    Prog.via ora (assemble sid (fun x => (call (Oracle.hash x) : Prog Oracle Oracle.Answer _)) pk msg p w y Z) := by
  simp only [assemble, via_bind, via_accepts', via_call, via_pure]
theorem noDraw_assemble (sid pk msg p w y Z) :
    NoDraw (assemble sid (fun x => (call (Oracle.hash x) : Prog Oracle Oracle.Answer _)) pk msg p w y Z) := fun _ _ _ _ => trivial
attribute [local irreducible] pick pickAt assemble digest Safe Hop.eval in
theorem Sound.gather (h : Sound g bad J s i m cmd) (key msg pub W Z) :
    Safe g bad Q s i (Done g bad s i n cmd False) (Sets.gather n m key msg pub W Z) J := by
  unfold Sets.gather
  refine Safe.oracle (Safe.mu (Safe.picked (key := key) ?_))
  generalize pickAt g n key msg _ = r
  cases r with
  | none => exact h.quiet
  | some p =>
    dsimp only
    rw [assemble_via]
    refine Safe.via (noDraw_assemble ..) ?_
    generalize Hop.eval g _ = σ
    unfold Safe
    exact ⟨fun _ e => (h.set (r := none) nofun nofun).later e.le, nofun, fun _ hk => by simp at hk, by simp⟩

/-- The party sends for an attempt under the view `x :: L`, after the views before it. -/
theorem Sound.sendOnline (h : Sound g bad J s i m cmd) {sid a msg old x S k D dw L y} {P : α → Joint → Prop} {kk : Unit → Party α}
    (sp : (sid, a) ∈ m.spent) (q : J.Passed g bad ⟨sid, .batch old x S k, none, [.loaded D dw]⟩)
    (st : s.started i (.sign ⟨x, S, msg, .attempt sid a⟩))
    (path : Path g sid (.batch old x S k) (J.pub g bad sid (.batch old x S k) a) msg D dw (L ++ [.loaded D dw]))
    (past : ∀ msg' L', J.Sent i sid a msg' L' → msg' = msg ∧ L' <:+ L ++ [.loaded D dw])
    (only : ∀ n' msg' c' L', m.runs n' = some (.online sid a msg' c' L') → n' = n)
    (hk : ∀ J', (∀ c, Sound g bad J' s i (m.set n (Run.online sid a msg c L)) cmd) → Sound g bad J' s i (m.set n none) cmd →
      Safe g bad Q s i P (kk ()) J') :
    Safe g bad Q s i P (act (.send (Place.at ⟨sid, .batch old x S k, some (a, msg), L ++ [.loaded D dw]⟩) y) >>= kk) J := by
  refine ⟨fun _ e => .inr ?_, fun r J' w => ?_⟩
  · cases e
    exact ⟨rfl, ⟨q.1.1, old, x, S, k, D, dw, rfl, st, q, path⟩, fun _ _ e => by cases e; exact past⟩
  have e := w.2.1
  have split {sid' a' msg' L'} (v : J'.Sent i sid' a' msg' L') :
      (sid' = sid ∧ a' = a ∧ msg' = msg ∧ L' = L ++ [.loaded D dw]) ∨ J.Sent i sid' a' msg' L' := by
    obtain ⟨t, S', v⟩ := v
    exact (w.2.2 _ _ v).imp (fun c => by cases c; exact ⟨rfl, rfl, rfl, rfl⟩) fun c => ⟨t, S', c⟩
  have b := h.set (n := n) (r := none) nofun nofun
  have base : Sound g bad J' s i (m.set n none) cmd := by
    refine ⟨fun o z v => ?_, fun o z v => ?_, fun n' r v => (b.runs n' r v).mono e (.refl s) (fun _ => id) subset_rfl
      (fun _ _ => Joint.Pubs.grows e) fun _ _ _ _ _ c _ _ u => (split u).resolve_left ?_, b.apart, fun _ _ _ _ u => ?_⟩
    · obtain ⟨a, b, d⟩ := h.stored o z v; exact ⟨a, e.key _ b, e.kept _ d⟩
    · obtain ⟨S, k, a, b, d, f⟩ := h.loaded o z v; exact ⟨S, k, a, b, e.passed _ d, f.grows e d.1.1⟩
    · rintro ⟨rfl, rfl, -⟩
      subst c
      have ne : n' ≠ n := fun c => by simp only [Machine.set, c, update_self] at v; cases v
      exact ne (only _ _ _ _ ((update_of_ne ne ..).symm.trans v))
    · rcases split u with ⟨rfl, rfl, -⟩ | u
      exacts [sp, h.spent _ _ _ _ u]
  refine hk J' (fun c => ?_) base
  have := base.set (n := n) (r := some (.online sid a msg c L)) (fun _ v => by
    cases v
    refine ⟨sp, old, x, S, k, D, dw, e.passed _ q, st, by unfold Joint.pub at path ⊢; rwa [e.lead q.1.1], fun msg' L' u => ?_⟩
    rcases split u with ⟨-, -, rfl, rfl⟩ | u
    exacts [⟨rfl, List.suffix_refl _⟩, past _ _ u]) fun _ _ _ _ _ v n' _ _ _ u => by
      cases v
      by_contra ne
      exact ne (only _ _ _ _ ((update_of_ne ne ..).symm.trans u))
  simpa only [Machine.set, update_idem] using this

attribute [local irreducible] pick pickAt digest Sets.openV Attempt.openW Attempt.openCheck Attempt.respond pubDigits Safe in
theorem Sound.online (F : J.Inv g bad Q s) (h : Sound g bad J s i m cmd) {sid a msg c c' y L} (run : m.runs n = some (.online sid a msg c' L)) :
    Safe g bad Q s i (Done g bad s i n cmd False) (Sets.online i n m sid a msg c (y :: L)) J := by
  obtain ⟨sp, old, x, S, k, D, dw, q, st, path, past⟩ := h.runs n _ run
  have only n' msg' c' L' (v : m.runs n' = some (.online sid a msg' c' L')) : n' = n := h.apart _ _ _ _ _ _ _ _ _ _ v run
  unfold Sets.online
  cases ld : m.loaded sid with
  | none => exact h.quiet
  | some b =>
    obtain ⟨S', k', e, -, q', pub⟩ := h.loaded sid b ld
    obtain ⟨t, rn, old', x', D', dw'⟩ := b
    obtain rfl : t = .batch old' x' S' k' := e
    cases F.place_eq q.1.1.1 q'.1.1.1 q.1.2.1 q'.1.2.1 rfl rfl
    have go {y'} (p : Path g sid (.batch old x S k) (J.pub g bad sid (.batch old x S k) a) msg D' dw' ((y :: L) ++ [.loaded D' dw'])) {kk : Unit → Machine.Result}
        (hk : ∀ J', (∀ c, Sound g bad J' s i (m.set n (Run.online sid a msg c (y :: L))) cmd) → Sound g bad J' s i (m.set n none) cmd →
          Safe g bad Q s i (Done g bad s i n cmd False) (kk ()) J') :=
      h.sendOnline (y := y') sp q st p (fun m' L' u => (past m' L' u).imp_right (·.trans (List.suffix_cons _ _))) only hk
    refine Safe.oracle ?_
    dsimp only
    split
    · contradiction
    · rename_i W e; cases e
      have pe : (attempt sid (m.got sid false) ((Task.batch old x S k).first i) (g (.expandA x.key.1)) a).pub = J.pub g bad sid (.batch old x S k) a :=
        congrArg (fun z : Slot → _ => pubDigits sid _ (z a)) pub
      refine Safe.openV (key := x.key) fun r hr => ?_
      cases r with
      | none => exact (h.set (r := none) nofun nofun).quiet
      | some p =>
        cases path
        exact go (.two (pe ▸ hr.symm)) fun _ w _ => (w _).quiet
    · rename_i e; cases e; cases path; exact go (.three ‹_›) fun _ w _ => (w _).quiet
    · rename_i e; cases e; cases path; exact go (.four ‹_›) fun _ _ w => w.quiet
    · exact h.quiet

attribute [local irreducible] Sets.gather Machine.keying Machine.join Sets.batch pick in
theorem Sound.step (F : J.Inv g bad Q s) (h : Sound g bad J s i m cmd) (x : Command τ ⊕ In)
    (now : ∀ c, x = .inl c → cmd n c ∧ ((∀ r, c = .sign r → Takes m x) → s.started i c)) :
    Safe g bad Q s i (Done g bad s i n cmd (Takes m x)) (Sets.step i n m x) J := by
  have no {p} (nt : ¬ Takes m x) (v : Safe g bad Q s i (Done g bad s i n cmd False) p J) : Safe g bad Q s i (Done g bad s i n cmd (Takes m x)) p J := by
    rwa [eq_false nt]
  have reads {o z} (v : m.stored o = some z) {t} (e : t.old = some o ∧ ∀ o' h', (∃ S c, t = .reshare o' h' S c) ∨ (∃ S k, t = .batch o' h' S k) →
      h' = z.hold) : J.Reads s t := fun o' h' c => by
    obtain rfl : o' = o := by rcases c with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact Option.some.inj e.1
    exact e.2 _ _ c ▸ h.stored _ z v
  rcases x with c | y
  · obtain ⟨cm, st⟩ := now c rfl
    show Safe _ _ _ _ _ _ (Sets.start i n m c) J
    unfold Sets.start
    split
    · refine no id (h.fetch (fun _ _ _ _ => by rintro (⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩)) (fun _ w => w.quiet) fun J' f e w d _ _ => ?_)
      exact w.keying [] ⟨d.2, rfl, fun _ q => by cases q; exact cm, nofun, nofun⟩
    · exact no id (h.set (fun _ q => by cases q; exact ⟨_, _, _, _, rfl, rfl, cm, nofun⟩) (by nofun)).quiet
    · refine no id ?_
      split_ifs with v
      swap; · exact h.quiet
      obtain ⟨z, v, rfl⟩ := v
      refine h.fetch (fun _ _ => reads v ⟨rfl, by rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩); rfl⟩) (fun _ w => w.quiet) fun J' f e w d _ _ => ?_
      exact w.keying [] ⟨d.2, rfl, nofun, fun _ _ _ _ q => by cases q; exact st nofun, nofun⟩
    · refine no id ?_
      split_ifs with v
      swap; · exact h.quiet
      obtain ⟨z, v⟩ := Option.isSome_iff_exists.1 v
      exact ⟨.inr (by rw [(h.stored _ z v).2.1]; rfl), fun r J' q =>
        ⟨fun _ e => (h.same q.2.1 q.2.2).later e.le, nofun, by simp, by simp⟩⟩
    · refine no id ?_
      rename_i sid old S k
      cases v : m.stored old with
      | none => exact h.quiet
      | some z =>
        refine h.fetch (fun _ _ => reads v ⟨rfl, by rintro _ _ (⟨_, _, ⟨⟩⟩ | ⟨_, _, ⟨⟩⟩); rfl⟩) (fun _ w => w.quiet) fun J' f e w d pub mem => ?_
        exact w.batch [] ⟨S, k, rfl, d.2, mem, pub rfl⟩
    · rename_i x S msg sid a
      split_ifs with v
      swap; · exact no v h.quiet
      rw [eq_true (show Takes m (.inl (.sign ⟨x, S, msg, .attempt sid a⟩)) from v)]
      obtain ⟨⟨b, ld, rfl, rfl⟩, fresh⟩ := id v
      obtain ⟨S', k', e, -, q, -⟩ := h.loaded sid b ld
      obtain ⟨t, rn, old', x', D', dw'⟩ := b
      obtain rfl : t = .batch old' x' S' k' := e
      let m' : Machine := { m with spent := insert (sid, a) m.spent }
      have h' : Sound g bad J s i m' cmd := ⟨h.stored, h.loaded, fun n' r u => (h.runs n' r u).mono (.refl none) (.refl s) (fun _ => id)
        (Set.subset_insert _ _) (fun _ _ _ => id) fun _ _ _ _ _ _ _ _ => id, h.apart, fun _ _ _ _ u => .inr (h.spent _ _ _ _ u)⟩
      unfold Sets.online
      rw [show m'.loaded sid = _ from ld]
      refine ⟨fun _ _ => .inr trivial, fun r J' w => ?_⟩
      refine (h'.same w.2.1 w.2.2).sendOnline (L := []) (.inl rfl) (w.2.1.passed _ q) (st fun _ _ => v) .one (fun _ _ u => ?_)
        (fun n' _ _ _ u => absurd (h.runs n' _ u).1 fresh) fun J'' u _ => ⟨fun _ e => (u none).later e.le, nofun, by simp, by simp⟩
      unfold Joint.Sent at u; rw [show J'.B.sent = _ from w.2.2] at u
      exact absurd (h.spent _ _ _ _ u) fresh
    · exact no id (h.set (fun _ q => by cases q; trivial) (by nofun)).quiet
    · refine no (fun t => ?_) h.quiet
      rename_i a1 a2 a3 a4 a5 a6 a7
      unfold Takes at t; split at t
      · rename_i e; cases e; exact a6 _ _ _ _ _ rfl
      · exact t
  · refine no id ?_
    unfold Sets.step
    dsimp only
    split
    · rename_i v; exact h.keying (_ :: _) (h.runs n _ v)
    · rename_i v; exact h.join _ (h.runs n _ v)
    · rename_i v; exact h.batch (_ :: _) (h.runs n _ v)
    · rename_i v; exact h.online F v
    · exact h.gather _ _ _ _ _
    · exact h.quiet
end Block.Sets.Middle.OnCore
