import Graupel.Moves.Proof.MirrorRel
/-! # Across resharing: what a clean ledger says of names and keys -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common
variable {L : Line} {kem : Kem} {CT : Type}

theorem tag_twofold {x x' : PrfIn CT} (t : Twofold x) (e : tagOf x' = tagOf x) : x' = x := by
  cases x <;> first | exact t.elim | skip
  all_goals (rcases x' with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> first | exact e | cases e)
theorem tag_idem (x : PrfIn CT) : tagOf (tagOf x) = tagOf x := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> rfl
theorem tag_pad {x : PrfIn CT} {i j k c} (e : tagOf x = tagOf (.base (.pad i j k c))) : x = .base (.pad i j k c) := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> first | exact e | cases e
theorem tag_gate {x : PrfIn CT} {i j d t} (e : tagOf x = tagOf (.base (.gate i j d t))) : x = .base (.gate i j d t) := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> first | exact e | cases e
theorem tag_coins {x : PrfIn CT} {i z u c} (e : tagOf x = tagOf (.base (.coins i z u c))) : ∃ u' c', x = .base (.coins i z u' c') := by
  rcases x with (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> cases e
  exact ⟨_, _, rfl⟩

namespace Vault
variable {v v' : Vault L kem} {h : Label L kem.CT} {k : Key} {x : PrfIn kem.CT}
theorem Claims.of (u : .used h k x true ∈ v.log) : v.Claims h k x := ⟨x, rfl, u⟩
theorem Claims.mono (s : v.log ⊆ v'.log) (c : v.Claims h k x) : v'.Claims h k x := c.imp fun _ u => ⟨u.1, s u.2⟩
theorem Claims.tag {x'} (e : tagOf x' = tagOf x) (c : v.Claims h k x) : v.Claims h k x' := c.imp fun _ u => ⟨u.1.trans e.symm, u.2⟩
theorem claimed_mono (s : v.log ⊆ v'.log) (y) (c : v.claimed y) : v'.claimed y := let ⟨h, k, u⟩ := c; ⟨h, k, s u⟩
theorem shown_some (e : v.shown k x = some h) : v.Claims h k x ∧ ¬ v.Hidden h := by
  obtain ⟨y, u, e⟩ := List.exists_of_findSome?_eq_some e
  split at e
  · split_ifs at e with c
    cases e; obtain ⟨rfl, c⟩ := c; exact ⟨⟨_, c.1, u⟩, c.2⟩
  · cases e
theorem shown_none : v.shown k x = none ↔ ∀ h, v.Claims h k x → v.Hidden h := by
  refine ⟨fun e h ⟨x', t, u⟩ => by_contra fun n => ?_, fun a => Option.eq_none_iff_forall_ne_some.2 fun h e =>
    (shown_some e).2 (a h (shown_some e).1)⟩
  simpa [t, n] using List.findSome?_eq_none_iff.1 e _ u
/-- An event that is no read under a key that is shown leaves the shown names as they are. -/
theorem shown_note {e : Event L kem.CT} (n : ∀ h k x, e = .used h k x true → v.Hidden h) (k x) : (v.note e).shown k x = v.shown k x := by
  unfold shown note
  rw [List.findSome?_cons]
  split
  · rename_i q; split at q
    · rw [if_neg fun c => c.2.2 (n _ _ _ rfl)] at q; cases q
    · cases q
  · rfl
theorem claimed_note {e : Event L kem.CT} (n : ∀ h k y, e ≠ .used h k (.base y) true) : (v.note e).claimed = v.claimed :=
  funext fun _ => propext ⟨fun ⟨h, k, u⟩ => ⟨h, k, (List.mem_cons.1 u).resolve_left fun q => n _ _ _ q.symm⟩,
    claimed_mono (List.subset_cons_self ..) _⟩
theorem Twin.refl (v : Vault L kem) : v.Twin v := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Twin.symm (t : v.Twin v') : v'.Twin v :=
  ⟨t.1.symm, t.2.symm, t.3.symm, t.4.symm, t.5.symm, t.6.symm, t.7.symm, t.8.symm, fun s c => (t.9 s c).symm⟩
theorem Twin.trans {v'' : Vault L kem} (t : v.Twin v') (u : v'.Twin v'') : v.Twin v'' :=
  ⟨u.1.trans t.1, u.2.trans t.2, u.3.trans t.3, u.4.trans t.4, u.5.trans t.5, u.6.trans t.6, u.7.trans t.7, u.8.trans t.8,
    fun s c => (u.9 s c).trans (t.9 s c)⟩
/-- An event that is no capsule changes no name. -/
theorem twin_note (v : Vault L kem) {e : Event L kem.CT} (n : ∀ c k a b u, e ≠ .wrapped c k a b u) : v.Twin (v.note e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun s c => by
    unfold label note
    cases e <;> first | rfl | exact (n _ _ _ _ _ rfl).elim⟩
theorem Twin.label (t : v.Twin v') (s u) : v'.label s u = v.label s u := by
  cases u
  exacts [rfl, by simp only [Vault.label, t.origin], by simp only [Vault.label, t.dest], t.got .., by simp only [Vault.label, t.link]]
theorem Twin.hidden (t : v.Twin v') : v'.Hidden = v.Hidden := by funext h; simp only [Hidden, t.fallen]
theorem Twin.inside (t : v.Twin v') : v'.Inner = v.Inner := by funext h; simp only [Inner, t.inner]
theorem Twin.outside (t : v.Twin v') : v'.Outer = v.Outer := by funext h; simp only [Outer, t.inner]
theorem Inner.not_outer {o} (a : v.Inner o) : ¬ v.Outer o := fun ⟨d, e, q⟩ => nomatch (a d e).symm.trans q
end Vault

namespace Mirror
variable {l l' : List (Mark L kem.CT)} {h h' : Label L kem.CT} {k k' : Key} {x x' : PrfIn kem.CT} {u u' : Bool}
theorem later_mark {α : Type} {a b : α} : ∀ {l : List α}, a ∈ l → b ∈ l → a ≠ b →
    (∃ t, a :: t <:+ l ∧ b ∈ t) ∨ ∃ t, b :: t <:+ l ∧ a ∈ t
  | c :: l, p, q, n => by
    rcases List.mem_cons.1 p with rfl | p'
    · exact .inl ⟨l, List.suffix_rfl, (List.mem_cons.1 q).resolve_left n.symm⟩
    rcases List.mem_cons.1 q with rfl | q'
    · exact .inr ⟨l, List.suffix_rfl, p'⟩
    exact (later_mark p' q' n).imp (Exists.imp fun _ e => ⟨e.1.trans (List.suffix_cons ..), e.2⟩)
      (Exists.imp fun _ e => ⟨e.1.trans (List.suffix_cons ..), e.2⟩)
theorem Clean.mono (c : Clean l) (s : l' <:+ l) : Clean l' :=
  ⟨fun ⟨e, t, a, b⟩ => c.1 ⟨e, t, a.trans s, b⟩, fun ⟨e, t, a, b⟩ => c.2 ⟨e, t, a.trans s, b⟩⟩
theorem uses_event : (Mark.event (.used h k x u)).Uses h k x := by
  cases u; exacts [.inr rfl, .inl ⟨rfl, rfl, rfl⟩]
variable (c : Clean l)
include c
/-- An input that is not twofold has one name. -/
theorem Clean.one_name (a : .event (.used h k x u) ∈ l) (b : .event (.used h' k' x' u') ∈ l) (n : ¬ Twofold x) (e : tagOf x' = tagOf x) :
    h' = h := by_contra fun q => by
  have n' : ¬ Twofold x' := fun t => n (tag_twofold t e.symm ▸ t)
  rcases later_mark a b (fun z => q (by cases z; rfl)) with ⟨t, s, m⟩ | ⟨t, s, m⟩
  · exact c.2 ⟨_, t, s, .inr ⟨_, _, _, uses_event, .inl ⟨n, _, q, _, _, e, _, m, uses_event⟩⟩⟩
  · exact c.2 ⟨_, t, s, .inr ⟨_, _, _, uses_event, .inl ⟨n', _, Ne.symm q, _, _, e.symm, _, m, uses_event⟩⟩⟩
/-- A name has one key. -/
theorem Clean.one_key (a : .event (.used h k x u) ∈ l) (b : .event (.used h k' x' u') ∈ l) : k' = k := by_contra fun q => by
  rcases later_mark a b (fun z => q (by cases z; rfl)) with ⟨t, s, m⟩ | ⟨t, s, m⟩
  · exact c.2 ⟨_, t, s, .inr ⟨_, _, _, uses_event, .inr (.inr (.inl ⟨_, q, _, _, m, uses_event⟩))⟩⟩
  · exact c.2 ⟨_, t, s, .inr ⟨_, _, _, uses_event, .inr (.inr (.inl ⟨_, Ne.symm q, _, _, m, uses_event⟩))⟩⟩
/-- A key and an input that were read while hidden have one name. -/
theorem Clean.one_claim (a : .event (.used h k x true) ∈ l) (b : .event (.used h' k x' true) ∈ l) (e : tagOf x' = tagOf x) : h' = h := by
  by_cases n : Twofold x
  swap; · exact c.one_name a b n e
  obtain rfl := tag_twofold n e
  refine by_contra fun q => ?_
  rcases later_mark a b (fun z => q (by cases z; rfl)) with ⟨t, s, m⟩ | ⟨t, s, m⟩
  · exact c.1 ⟨_, t, s, .inr (.inr (.inr (.inr (.inl ⟨fun d => c.2 ⟨_, t, s, d⟩, _, _, _, _, ⟨rfl, rfl, rfl⟩, q, _, m, rfl, rfl, rfl⟩))))⟩
  · exact c.1 ⟨_, t, s, .inr (.inr (.inr (.inr (.inl ⟨fun d => c.2 ⟨_, t, s, d⟩, _, _, _, _, ⟨rfl, rfl, rfl⟩, Ne.symm q, _, m,
      rfl, rfl, rfl⟩))))⟩
/-- A tag that passed under a hidden key was sent under the same name. -/
theorem Clean.told {y} (a : .passed h y ∈ l) : .told h y ∈ l := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem a
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (by_contra fun n =>
    c.1 ⟨_, t, List.suffix_append .., .inr (.inr (.inl ⟨_, _, rfl, n⟩))⟩))
/-- A name that is claimed and not hidden is the shown one. -/
theorem Clean.shown {v : Vault L kem} (b : ∀ h k x, .used h k x true ∈ v.log → .event (.used h k x true) ∈ l) (a : v.Claims h k x)
    (n : ¬ v.Hidden h) : v.shown k x = some h := by
  cases e : v.shown k x with
  | none => exact (n (Vault.shown_none.1 e h a)).elim
  | some g =>
    obtain ⟨⟨y, p, q⟩, -⟩ := Vault.shown_some e; obtain ⟨y', p', q'⟩ := a
    exact congrArg some (c.one_claim (b _ _ _ q') (b _ _ _ q) (p.trans p'.symm))
theorem Clean.same {v v' : Vault L kem} (b : ∀ e ∈ v.log, .event e ∈ l) (s : v.Same v') (k x) : v'.shown k x = v.shown k x := by
  cases e : v.shown k x with
  | none => exact Vault.shown_none.2 fun h ⟨y, p, q⟩ => s.toTwin.hidden ▸ Vault.shown_none.1 e h ⟨y, p, s.back _ _ _ q⟩
  | some g =>
    obtain ⟨⟨y, p, q⟩, n⟩ := Vault.shown_some e
    exact c.shown (fun _ _ _ u => b _ (s.back _ _ _ u)) ((s.covers _ _ _ q).tag p.symm) (s.toTwin.hidden ▸ n)
end Mirror
theorem Vault.Same.shown {v v' : Vault L kem} {led : List (Mark L kem.CT)} (h : v.Same v') (c : Mirror.Clean led)
    (e : ∀ y ∈ v.log, .event y ∈ led) (k x) : v'.shown k x = v.shown k x := c.same e h k x
end Graupel.Reshare.Moves
