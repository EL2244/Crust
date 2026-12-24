import Common.Hops.Proof.On
import MoulinHelped.Proof.Approvals.JoinPath
import MoulinHelped.Proof.LinkMachSound
open MoulinHelped.Linking.Mch
noncomputable section
namespace MoulinHelped.Approvals.Join
open Classical Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Mch
open Common (Layer Game Nothing Gains Sends onBelow)
open Common.Hop (second comp_on)
open Moulin.Proof.Box (X Ora)
variable {G : Setup} {α β : Type} (k : Kit G)

abbrev Lc := Prog (Cell ⊕ Ora) (Two Cell.Ans Ora.Ans)
abbrev Tables := (z : Cell ⊕ Ora) → Two Cell.Ans Ora.Ans z
instance : ∀ z, Countable (Two Cell.Ans Ora.Ans z) := fun | .inl _ | .inr _ => inferInstance
def real' (x : Move G) (z : GameState G) : X (x.Reply × GameState G) := host (mode realHooks fun _ _ _ => pure 0) x z
abbrev below := Hop.under Cell.Ans (real' (G := G))
def hostL (y : StepCall G ⊕ SecretCall G) (σ : HiddenStore G × GameState G) : Lc (Beneath G y × HiddenStore G × GameState G) :=
  Law.nest (relay k Unit).host below y σ
def firstL : Lc ((Party G → Bytes) × HiddenStore G × GameState G) := second (pure ((), GameState.init)) >>= fun y =>
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((relay k Unit).first y.1).serve below y.2
def flat (l : α → HiddenStore G × GameState G → Lc Bool) : Game (Party G → Bytes) (Beneath G) α :=
  .on (laws Cell.law Ora.law) (firstL k) (hostL k) l
theorem ideal_eq (last : α → State G → X Bool) (C) :
    (game last).chance ((relay k α).run C) = (flat k fun a s => second (last a s.2.2)).chance C :=
  comp_on (relay k α) Ora.law (pure ((), GameState.init)) real' (fun a z => last a z.2) C

variable (g : Tables)
abbrev oOf : Oracles := fun z => g (.inr z)
abbrev cOf (c : Cell) : c.Ans := g (.inl c)
abbrev hOf : Bytes → Dig := fun x => g (.inl (.pub (.hash x)))
theorem fixed_second (p : X β) : fixed g (second p : Lc β) = fixed (oOf g) p := fixed_via _ _ _ (fun _ => rfl) p
def ActL : (y : StepCall G ⊕ SecretCall G) → GameState G → Beneath G y → GameState G → Prop
  | .inl (.move x), z, y, z' => Does (oOf g) x z y z'
  | .inl (.reply c r p ..), z, y, z' => Does (oOf g) (.reply c r p) z y z'
  | .inl (.next c r p), z, y, z' => Does (oOf g) (.online (.next c r p)) z y z'
  | .inl (.fastSign c ts m x), z, y, z' => Does (oOf g) (.online (.fastSign c ts m x)) z y z'
  | .inl (.fastNext c r x), z, y, z' => Does (oOf g) (.online (.fastNext c r x)) z y z'
  | .inr x, z, y, z' => Answers (hOf g) x y ∧ z' = z
theorem at_move (x : Move G) (z : GameState G) : At g (fun r => Does (oOf g) x z r.1 r.2) (second (real' x z) : Lc _) := by
  unfold At; rewrite [fixed_second]; exact fun _ m => m
theorem at_cells {P : β → Prop} {p : Sh β} (u : At (cOf g) P p) (z : GameState G) : At g (fun r => P r.1 ∧ r.2 = z)
    ((p.via fun y => (.ask (.inr y) .ret : Prog (Move G ⊕ Cell) (Two Move.Reply Cell.Ans) _)).serve below z) := by
  induction p with
  | ret a => exact at_pure ⟨u a ((PMF.mem_support_pure_iff ..).2 rfl), rfl⟩
  | draw q f ih =>
    intro r m
    change r ∈ (q.bind _).support at m
    rw [PMF.mem_support_bind_iff] at m
    obtain ⟨b, v, m⟩ := m
    exact ih b (fun a w => u a ((PMF.mem_support_bind_iff ..).2 ⟨b, v, w⟩)) r m
  | ask x f ih => exact ih _ u
theorem at_answers (s : HiddenStore G) (x : SecretCall G) : At (cOf g) (fun r => Answers (hOf g) x r.1) (s.answer k x) := by
  cases x
  case ask f => cases f; exacts [at_pure (g := cOf g) rfl, at_any fun _ => trivial, at_any fun _ => trivial]
  case hash y => exact at_pure (g := cOf g) rfl
  case tag n y => exact at_map (at_any fun _ => by simp [Answers, Stream.read])
  all_goals exact at_any fun _ => trivial
theorem at_low (y : StepCall G ⊕ SecretCall G) (σ : HiddenStore G × GameState G) : At g (fun r => ActL g y σ.2 r.1 r.2.2) (hostL k y σ) := by
  rcases y with (x | ⟨c, r, p, d, v⟩ | ⟨c, r, p⟩ | ⟨c, ts, m, x⟩ | ⟨c, r, x⟩) | x
  · exact at_map (at_bind (at_move g x σ.2) fun _ u => at_pure u)
  · exact at_map (at_bind (at_move g (.reply c r p) σ.2) fun _ u => at_pure u)
  · exact at_map (at_bind (at_move g (.online (.next c r p)) σ.2) fun _ u => at_pure u)
  · exact at_map (at_bind (at_move g (.online (.fastSign c ts m x)) σ.2) fun _ u => at_pure u)
  · exact at_map (at_bind (at_move g (.online (.fastNext c r x)) σ.2) fun _ u => at_pure u)
  · exact at_map (at_cells g (at_answers k g σ.1 x) σ.2)
theorem at_first : At g (fun r => r.2.2 = GameState.init) (firstL k) :=
  at_map ((at_cells g (at_true (HiddenStore.first k)) GameState.init).mono fun _ u => u.2)

variable {g}
theorem path_inner {p : Low G β} (u : Only Mch.Inner p) {z b z'} (h : Path (ActL g) p z b z') : z' = z := by
  induction p generalizing z with
  | ret a => exact h.2
  | draw q f ih => obtain ⟨a, h⟩ := h; exact ih a (u a) h
  | ask x f ih =>
    obtain ⟨y, z₁, v, h⟩ := h
    rcases x with x | x
    · exact u.1.elim
    · exact (ih y (u.2 y) h).trans v.2
theorem path_one {x : StepCall G ⊕ SecretCall G} {z y z'} (h : Path (ActL g) (.ask x .ret : Low G _) z y z') : ActL g x z y z' := by
  obtain ⟨y', z₁, v, rfl, rfl⟩ := h; exact v
theorem path_skip {p : Low G β} (u : Only Mch.Inner p) {f : β → Low G α} {z b z'} (h : Path (ActL g) (p >>= f) z b z') :
    ∃ a, Path (ActL g) (f a) z b z' := by
  obtain ⟨a, z₁, v, h⟩ := path_bind h; exact ⟨a, path_inner u v ▸ h⟩
theorem acts_of (x : Vault G) {z y z'} (h : Path (ActL g) (x.answer true) z y z') : Acts (oOf g) (hOf g) x z y z' := by
  rcases x with x | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l
  · have u : (y, z') ∈ (PMF.pure (oOf g x, z)).support := path_one (x := .inl (.move (.online (.ora x)))) h
    rw [PMF.mem_support_pure_iff] at u; cases u; exact ⟨rfl, rfl⟩
  · obtain ⟨b, h', rfl⟩ := path_map h
    have u : (b, z') ∈ (PMF.pure ((z.1.tags, z.1.runs.length), z)).support := path_one (x := .inl (.move .look)) h'
    rw [PMF.mem_support_pure_iff] at u; cases u; exact ⟨rfl, rfl⟩
  · obtain ⟨b, h', rfl⟩ := path_map h
    have u : (b, z') ∈ (PMF.pure ((z.2.tags, z.2.runs.map (·.log.head?.elim .other (·.1.step)), z.2.stored.map fun y => (y.1, y.2.1)), z)).support :=
      path_one (x := .inl (.move (.online .look))) h'
    rw [PMF.mem_support_pure_iff] at u; cases u; exact ⟨List.length_map _, rfl, rfl⟩
  · exact path_one h
  · exact path_one h
  · simp only [Vault.answer, Acts] at h ⊢
    rcases e : l.runBelow with e' | e' <;> rw [e] at h
    · obtain ⟨named, h⟩ := path_skip (only_mapM fun j => only_seq (only_map _ (only_arc ..)) (only_arc ..)) h
      simp only [not_true, and_false, if_false] at h
      exact ⟨_, path_one (x := .inl (.reply e' r _ _ _)) h⟩
    · dsimp only [Sum.elim_inr] at h ⊢
      split_ifs at h ⊢
      · obtain ⟨v, h⟩ := path_skip (only_pads ..) h
        exact ⟨_, path_one (x := .inl (.fastNext e' r (v + l.extra))) h⟩
      · exact path_one (x := .inl (.next e' r p)) h
  · simp only [Vault.answer, Acts] at h ⊢
    rcases e : l.runBelow with e' | e' <;> rw [e] at h
    · obtain ⟨y, z₁, u, h⟩ := path_bind h
      refine .inr ⟨e', y, ?_⟩
      have : z' = z₁ := by
        split at h
        exacts [path_inner (only_seq (only_map _ (only_seeds ..)) (only_keys ..)) h, h.2]
      exact this ▸ path_one (x := .inl (.move (.abort e'))) u
    · exact .inl h.2
  · exact path_inner (only_seeds ..) h
  · exact path_one (x := .inr x) h
  · simp only [Vault.answer, Acts] at h ⊢
    obtain ⟨v, h⟩ := path_skip (only_pads ..) h
    exact ⟨v, path_one (x := .inl (.fastSign c ts msg v)) h⟩
  · exact Linking.Mch.bare_peek _ c r z _ (path_one (x := .inl (.move (.online (.peek c r)))) h)
  · have one (y j) : Only Mch.Inner (l.signed y j) := only_seq (only_map _ (only_safely rfl)) (only_safely rfl)
    exact path_inner (p := l.repad true) (only_map _ (only_mapM fun j => only_bind (one _ j) fun _ => only_map _ (only_ite (one _ j) trivial))) h

def hostV (x : Vault G) (σ : HiddenStore G × GameState G) : Lc (x.Reply × HiddenStore G × GameState G) := (x.answer true).serve (hostL k) σ
theorem at_vault (x : Vault G) (σ : HiddenStore G × GameState G) : At g (fun r => Acts (oOf g) (hOf g) x σ.2 r.1 r.2.2) (hostV k x σ) :=
  (at_path (·.2) (at_low k g) _ σ).mono fun _ h => acts_of x h
end MoulinHelped.Approvals.Join
