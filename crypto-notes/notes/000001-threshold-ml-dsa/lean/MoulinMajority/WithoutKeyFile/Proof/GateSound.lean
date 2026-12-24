import MoulinMajority.WithoutKeyFile.Proof.GateErase
open MoulinMajority.ByteBlame.Road MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.OnBytes
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.ByteBlame.Finding
open MoulinMajority.ByteBlame.Road.Empty (noted)
open MoulinMajority.WithoutKeyFile.Gate.Empty (WqM)
variable {G : Setup} {α β : Type} {k : Kit G} {g : Linking.Keep.Fix'} {N : ℕ} {z z' : ByteBlame.Road.St G} {ω : Ledger G} {X : Finset (Party G)}

abbrev Wired (G : Setup) := Prog (ByteMove G ⊕ Mark G) (Two ByteMove.Reply Mark.Reply)
variable (k g N) in
def Wr (P : β → ByteBlame.Road.St G → Ledger G → Prop) : Wired G β → ByteBlame.Road.St G → Ledger G → Prop
  | .ret a, z, ω => P a z ω
  | .draw p f, z, ω => ∀ b ∈ p.support, Wr P (f b) z ω
  | .ask (.inl x) f, z, ω => ∀ y z', ByteBlame.Road.Makes k g x z y z' → Wr P (f y) z' ω
  | .ask (.inr x) f, z, ω => ∀ y ∈ x.law.support, Wr P (f y) z (noted g N z ω x y)
variable {P P' : β → ByteBlame.Road.St G → Ledger G → Prop}
theorem Wr.mono {p : Wired G β} (h : Wr k g N P p z ω) (u : ∀ a z ω, P a z ω → P' a z ω) : Wr k g N P' p z ω := by
  induction p generalizing z ω with
  | ret a => exact u _ _ _ h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => rcases x with x | x; exacts [fun y z' m => ih y (h y z' m), fun y m => ih y (h y m)]
theorem Wr.bind {p : Wired G α} {f : α → Wired G β} (h : Wr k g N (fun a z ω => Wr k g N P (f a) z ω) p z ω) :
    Wr k g N P (p >>= f) z ω := by
  show Wr k g N P (p.bind f) z ω
  induction p generalizing z ω with
  | ret a => exact h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih => rcases x with x | x; exacts [fun y z' m => ih y (h y z' m), fun y m => ih y (h y m)]
theorem wr_up {p : Prog (ByteMove G) ByteMove.Reply β} (h : ∀ b z', Approvals.Path (ByteBlame.Road.Makes k g) p z b z' → P b z' ω) :
    Wr k g N P (p.via fun x => .ask (.inl x) .ret) z ω := by
  induction p generalizing z with
  | ret a => exact h a z ⟨rfl, rfl⟩
  | draw q f ih => exact fun a _ => ih a fun b z' u => h b z' ⟨a, u⟩
  | ask x f ih => exact fun y z₁ m => ih y fun b z' u => h b z' ⟨y, z₁, m, u⟩
theorem wr_sound (ok : k.Ok) {p : Wired G β} {s : Wires G} {τ : Flagged G} (h : Wr k g N P p (s, τ.1) ω) :
    Al k g N (fun r τ' => Lost τ'.1 ∨ P r.1 (r.2, τ'.1.1) τ'.2) (p.serve (marking (Wires.answer k)) s) (τ, ω) := by
  induction p generalizing s τ ω with
  | ret a => exact .inr h
  | draw p f ih => exact fun a u => ih a (h a u)
  | ask x f ih =>
    rcases x with x | x
    · rw [serve_ask, marking]
      refine Al.bind ((al_up (at_path k g ok (Wires.answer k x s) τ)).mono ?_)
      rintro ⟨y, s'⟩ ⟨τ', _⟩ ⟨u | u, rfl⟩
      exacts [(al_lost ok _ _ u).mono fun _ _ => .inl, ih y (h y (s', τ'.1) u)]
    · intro r m
      obtain ⟨y, m', rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      exact ih y (h y m')
theorem wqM_map {p : HubbedM G α} {f : α → β} (h : WqM k g N p z ω X fun a => P (f a)) : WqM k g N (f <$> p) z ω X P := by
  induction p generalizing z ω X with
  | ret a => exact h
  | draw q f ih => exact fun b m => ih b (h b m)
  | ask x f ih =>
    rcases x with (x | _ | x) | x
    exacts [⟨fun y z' m => ih y (h.1 y z' m), fun y m => ih y (h.2 y m)⟩, ih _ h, fun a z' m u => ih a (h a z' m u), fun y m => ih y (h y m)]
theorem after_cut (s : Log G) (x y) : (s.after k x y).cut = s.cut := by
  unfold Log.after; split <;> rfl

variable (F : Facts) (pass : Passes) (ok : k.Ok) (law : Lawful g)
include F pass ok law
variable (k g N) in
structure Between (Q : β → ByteBlame.Road.St G → Ledger G → Prop) (h : HubbedM G β) (s : Log G) (d : Hosts G) (z : ByteBlame.Road.St G) (ω : Ledger G) : Prop where
  (good : Good k g z) (joint : Joint d s z.1) (hub : ∃ X ⊆ s.cut, WqM k g N h z ω X Q)
theorem upTo_sound {Q : β → ByteBlame.Road.St G → Ledger G → Prop} {P : α × Hosts G → ByteBlame.Road.St G → Ledger G → Prop} {f : HubbedM G β → Log G → MetM G α}
    (u : ∀ h s d z ω, Rests h → Between k g N Q h s d z ω → Wr k g N P ((f h s).serve (marking (Approvals.answer k)) d) z ω)
    {p : HubbedM G β} {s d} (h : Between k g N Q p s d z ω) : Wr k g N P ((upToM k f p s).serve (marking (Approvals.answer k)) d) z ω := by
  induction p generalizing s d z ω with
  | ret a => exact u _ _ _ _ _ trivial h
  | draw q c ih => obtain ⟨hz, j, X, le, w⟩ := h; exact fun b m => ih b ⟨hz, j, X, le, w b m⟩
  | ask x c ih =>
    obtain ⟨hz, j, X, le, w⟩ := id h
    rcases x with (x | _ | x) | x
    · refine Wr.bind (wr_up fun ⟨y, d'⟩ z' path => ?_)
      obtain ⟨j', m | ⟨rfl, sk, cut⟩⟩ := (pass G k g ok law z hz).1 (.inr x) d s y d' z' j path
      · exact ih y ⟨good_steady F ok law x z y z' hz m, ⟨j'.1, j'.2, j'.3⟩, X, le.trans subset_union_left, w.1 y z' m⟩
      · exact ih y ⟨hz, ⟨j'.1, j'.2, j'.3⟩, _, union_subset_union le cut, w.2 y sk⟩
    · have e : s.parties.length = z.1.links.length := by rw [j.seats, tags, List.length_map, List.length_map]
      exact ih _ ⟨hz, j, X, le, e ▸ w⟩
    · exact u _ _ _ _ _ trivial h
    · exact fun y m => ih y ⟨hz, j, X, le, w y m⟩
theorem meet_sound {Q : β × List ℕ → ByteBlame.Road.St G → Ledger G → Prop}
    (keep : ∀ y ω x z r z', Good k g z → ByteBlame.Road.Makes k g x z r z' → Q y z ω → Q y z' ω) (p : Prog (Play G) Play.Reply α) :
    ∀ h s d z ω, Rests h → Between k g N Q h s d z ω → Wr k g N (fun r z ω => Good k g z ∧ ∀ y ∈ r.1.2.1, ∃ c, Q (y, c) z ω)
      ((meetM k p h s).serve (marking (Approvals.answer k)) d) z ω := by
  induction p with
  | ret a =>
    rintro h s d z ω r ⟨hz, -, X, -, w⟩
    obtain ⟨y, rfl⟩ | ⟨x, f, rfl⟩ := r.cases
    exacts [⟨hz, fun _ e => by cases e; exact ⟨_, w⟩⟩, ⟨hz, nofun⟩]
  | draw q c ih => exact fun h s d z ω r b a _ => ih a h s d z ω r b
  | ask x c ih =>
    intro h s d z ω r b
    obtain ⟨hz, j, X, le, w⟩ := id b
    rcases x with x | a
    · obtain ⟨n, e, -⟩ | ⟨y, e, -⟩ := meet_ask (k := k) x c h s <;> rw [e]
      swap; · exact ih y h s d z ω r b
      refine Wr.bind (wr_up fun ⟨y, d'⟩ z' path => ?_)
      obtain ⟨j', v⟩ := (pass G k g ok law z hz).1 x d s y d' z' j path
      have le' : X ⊆ (s.after k x y).cut := (after_cut s x y).symm ▸ le
      rcases x with x | x
      · obtain rfl : z' = z := v
        exact ih y h _ d' _ ω r ⟨hz, j', X, le', w⟩
      obtain m | ⟨rfl, -⟩ := v
      swap; · exact ih y h _ d' _ ω r ⟨hz, j', X, le', w⟩
      refine ih y h _ d' _ ω r ⟨good_steady F ok law x z y z' hz m, j', X, le', ?_⟩
      obtain ⟨e, rfl⟩ | ⟨e, f, rfl⟩ := r.cases
      exacts [keep _ _ _ _ _ _ hz m w, fun a z'' u v => w a z'' u (.head ⟨x, n x rfl, y, m⟩ v)]
    · obtain ⟨e, rfl⟩ | ⟨e, f, rfl⟩ := r.cases
      · exact ih _ _ s d z ω trivial b
      · exact upTo_sound (f := fun h s => meetM k (c (asked (h.via unmark))) h s) F pass ok law (fun h s d z ω => ih _ h s d z ω)
          ⟨hz, ⟨j.1, j.2, j.3⟩, ∅, empty_subset _, w _ z (le.trans subset_union_right) .refl⟩
omit ok law in
theorem soundM : SoundM := fun G k g ok law N n A Q top keep blank => by
  refine (congrArg _ (funext fun x => Al.zero ?_)).trans (Hop.Key.avg_const ..)
  let pk : Party G → Bytes := fun h => (k.K.gen (x h)).1
  have w := meet_sound (N := N) (Q := fun y => Q y.1) F pass ok law (fun y => keep y.1) (A pk) (hubM n) {} { pk := pk } (begun pk x) {}
    (rests_hub n) ⟨(F.goods G k g ok law).2 pk x, ⟨rfl, rfl, nofun⟩, ∅, empty_subset _, wqM_map (top pk x)⟩
  refine Al.bind ((wr_sound (P := Q) (s := { pk := pk }) (τ := ((begun pk x).2, false)) ok (Wr.bind (w.mono fun r z ω u =>
    Wr.bind (wr_up fun b z' path => ?_)))).mono fun r τ u v => u.elim v.1 (v.2 _))
  obtain rfl := (pass G k g ok law z u.1).2 _ _ _ _ path
  obtain ⟨⟨a, _ | y, o⟩, d⟩ := r
  exacts [blank _ _, (u.2 y rfl).choose_spec]
end MoulinMajority.WithoutKeyFile.Gate
