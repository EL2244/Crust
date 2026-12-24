import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersTidy
/-! # Hand-offs, takes, rounds and calls of the function make no nonce -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} {α : Type} {u : (s : Spot c) → s.V} {ω : Table c.p lock} {τ : Bool} {t t₁ t' : Trace c} {B B₁ B' : Back c}
  {F : Inp → Prop} {w : Where c} {k k₁ k' : Notes c} {key : Keys c} {n : ℕ} {e : Entry c} {b : Bytes}
attribute [local irreducible] Entry.blank

theorem tidy_end {a v : α} (g : Did' u τ ω w (pure (a, k₁)) B t (v, k') B' t') (ed : Edits k k₁) (s : k₁.seen = k.seen) : Tidy u k B t k' B' t' := by
  obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g; cases q; exact .still ed s
theorem did_ite {P : Prop} {inst : Decidable P} {p q : Steps c α} {a} (g : Did' u τ ω w (@ite _ P inst p q) B t a B' t') :
    (P ∧ Did' u τ ω w p B t a B' t') ∨ (¬ P ∧ Did' u τ ω w q B t a B' t') := by
  by_cases h : P
  · rw [if_pos h] at g; exact .inl ⟨h, g⟩
  · rw [if_neg h] at g; exact .inr ⟨h, g⟩
theorem hand_pts {ι κ : Type} {l : List ι} {m : List κ} {m' : List κ} {f : ι → κ → Inp} {g : κ → Inp} {o : κ → Bool} :
    ∀ x ∈ (l.flatMap fun a => m.map fun j => ((.val (f a j), false) : Point × Bool)) ++ m'.map fun j => (.mac (g j), o j), ∀ z, x.1 ≠ .dig z := by
  intro x hx z
  simp only [List.mem_append, List.mem_flatMap, List.mem_map] at hx
  rcases hx with ⟨_, -, _, -, rfl⟩ | ⟨_, -, rfl⟩ <;> nofun
theorem tidy_handOff (he : k.procs n = some e) {h v}
    (g : Did' u τ ω (whereOf key k (.inl ⟨.handOff n b, h⟩)) (handOff key n e k b) B t (v, k') B' t') : Tidy u k B t k' B' t' := by
  unfold handOff at g
  dsimp only at g
  split at g
  · exact tidy_end g (.refl _) rfl
  · rename_i o q _ hb hq
    rcases did_ite g with ⟨-, g⟩ | ⟨-, g⟩
    · exact tidy_end g (.refl _) rfl
    · obtain ⟨⟨d, k₁⟩, B₁, t₁, g1, g2⟩ := serves_bind.1 g
      obtain ⟨T, -, rfl, rfl⟩ := did_hashed g1
      obtain ⟨T', B₂, t₂, g2, g3⟩ := serves_bind.1 g2
      obtain ⟨out, B₃, t₃, g3, g4⟩ := serves_bind.1 g3
      have W : Spots u τ (· = (label "label", handInput key e q)) false (whereOf key k (.inl ⟨.handOff n b, h⟩)) := by
        simp only [whereOf, he, hq]
        exact ⟨fun _ _ => .pure _, fun _ => .pure _, Steady.map (Digs.use fun _ e => (Spot.dig.inj e).symm), .pure _, nofun⟩
      refine ((Tidy.still (Edits.list k _) rfl).trans T).trans ((Tidy.of ((hush_serve W (quiet_fetch hand_pts) g2).trans
        (hush_serve W (quiet_play rfl) g3)) (.refl _) rfl fun z hz => ?_).trans (tidy_end g4 ?_ rfl))
      · rw [hz, handInput, hb]; exact List.mem_cons_self
      · refine { Edits.refl _ with procs := ids_set he (by rfl), lists := ⟨?_, List.suffix_cons _ _, List.prefix_rfl, List.suffix_rfl, List.suffix_rfl⟩ }
        show k.labels <+: ite _ _ _
        split_ifs; exacts [List.prefix_rfl, List.prefix_append _ _]
  · exact tidy_end g (.refl _) rfl
variable {i : Fin c.N} {r : Run c.p} {z : Holder c}
/-- A take, with the input of its label noted if it gets so far. -/
theorem tidy_take {v} (g : Did' u τ ω .none (take key i r z k b) B t (v, k') B' t') : Tidy u k B t k' B' t' ∧
    ∀ q rid shown given f, read (takeBytes c.k) b = some ⟨(q, rid, shown, given), f⟩ → q.Rules (c.setting r 0) → i ∈ q.S (c.setting r 0) →
      (read (shownBytes (g := q.groups.length) (k := c.k)) shown).isSome → q.nonces.getD ((q.S (c.setting r 0)).idxOf i) [] ∈ z.live →
      (label "label", [ofFn (dig r), rid, q.bytes, shown]) ∈ k'.seen.map (·.1) := by
  have W : Spots u τ (fun _ => False) false (.none : Where c) := spots_none
  unfold take at g
  dsimp only at g
  split at g
  · rename_i h; exact ⟨tidy_end g (.refl _) rfl, fun _ _ _ _ _ e => by rw [h] at e; cases e⟩
  rename_i q rid shown given f h
  rcases did_ite g with ⟨r1, g⟩ | ⟨-, g⟩
  · exact ⟨tidy_end g (.refl _) rfl, fun _ _ _ _ _ e a b => by rw [h] at e; cases e; exact absurd ⟨a, b⟩ r1⟩
  split at g
  · rename_i h2; exact ⟨tidy_end g (.refl _) rfl, fun _ _ _ _ _ e _ _ a => by rw [h] at e; cases e; rw [h2] at a; cases a⟩
  rcases did_ite g with ⟨r2, g⟩ | ⟨-, g⟩
  · exact ⟨tidy_end g (.refl _) rfl, fun _ _ _ _ _ e _ _ _ a => by rw [h] at e; cases e; exact absurd a r2⟩
  obtain ⟨⟨d, k₁⟩, B₁, t₁, g1, g2⟩ := serves_bind.1 g
  obtain ⟨T, -, rfl, rfl⟩ := did_hashed g1
  have fin {k₁ B₁ t₁} {mv : Move c.p lock} {a k₂} (q : noisy false (.inl mv) = false) (ed : Edits k₁ k₂) (s : k₂.seen = k₁.seen)
      (g : Did' u τ ω .none (play mv >>= fun _ => pure (a, k₂)) B₁ t₁ (v, k') B' t') : Tidy u k₁ B₁ t₁ k' B' t' := by
    obtain ⟨_, _, _, g1, g2⟩ := serves_bind.1 g
    exact (Tidy.of (hush_serve W (quiet_play q) g1) (.refl _) rfl nofun).trans (tidy_end g2 ed s)
  have T₂ : Tidy u { k with seen := ((label "label", [ofFn (dig r), rid, q.bytes, shown]), d) :: k.seen } B₁ t₁ k' B' t' := by
    dsimp only at g2
    split at g2
    · exact fin rfl (.put _ _ _ _) rfl g2
    obtain ⟨T', B₂, t₂, g2, g3⟩ := serves_bind.1 g2
    refine (Tidy.of (hush_serve W (quiet_fetch hand_pts) g2) (.refl _) rfl nofun).trans ?_
    rcases did_ite g3 with ⟨-, g3⟩ | ⟨-, g3⟩
    · exact fin rfl (.put _ _ _ _) rfl g3
    · refine fin rfl ?_ ?_ g3
      · exact ⟨fun _ => rfl, List.prefix_rfl, ⟨rfl, rfl, rfl, rfl⟩, List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, List.prefix_append _ _,
          List.suffix_rfl, List.suffix_rfl⟩
      · rfl
  exact ⟨T.trans T₂, fun _ _ _ _ _ e _ _ _ _ => by rw [h] at e; cases e; exact (T₂.edits.seen.map _).subset List.mem_cons_self⟩
/-- The digest of a chain, and its inputs. -/
def chainAt' (u : (s : Spot c) → s.V) (m : GyreHelped.Name) (msg : Bytes) : List (List Fq) → Bytes × List Inp
  | [] => (ofFn (u (.dig (firstInp m msg)) : Dig), [firstInp m msg])
  | x :: l => let y := chainAt' u m msg l; (ofFn (u (.dig (nextInp y.1 x)) : Dig), nextInp y.1 x :: y.2)
theorem linkAt_within {m msg l d} (g : Go u τ (linkAt m msg l) t d t') : d = (chainAt' u m msg l).1 ∧ Within (· ∈ (chainAt' u m msg l).2) t t' := by
  induction l generalizing d t' with
  | nil =>
    refine ⟨?_, Digs.digAt List.mem_cons_self _ _ _ g⟩
    obtain ⟨_, g₁, rfl⟩ := go_map.1 g; rw [(go_use.1 g₁).1]; rfl
  | cons x l ih =>
    obtain ⟨d', t₁, g1, g2⟩ := go_bind.1 g
    obtain ⟨rfl, h⟩ := ih g1
    refine ⟨?_, (h.mono fun _ m => List.mem_cons_of_mem _ m).trans (Digs.digAt List.mem_cons_self _ _ _ g2)⟩
    obtain ⟨_, g₁, rfl⟩ := go_map.1 g2; rw [(go_use.1 g₁).1]; rfl
theorem did_linked {m msg l d} (g : Did' u τ ω w (linked k m msg l) B t (d, k') B' t') :
    Tidy u k B t k' B' t' ∧ d = (chainAt' u m msg l).1 ∧ ∀ z ∈ (chainAt' u m msg l).2, z ∈ k'.seen.map (·.1) := by
  induction l generalizing d k' B' t' with
  | nil =>
    obtain ⟨⟨v, k₁⟩, _, _, g1, g2⟩ := serves_bind.1 g
    obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g2; cases q
    obtain ⟨T, rfl, rfl, -⟩ := did_hashed g1
    exact ⟨T, rfl, fun z hz => List.mem_singleton.1 hz ▸ List.mem_cons_self⟩
  | cons x l ih =>
    obtain ⟨⟨d₁, k₁⟩, _, _, g1, g2⟩ := serves_bind.1 g
    obtain ⟨T, rfl, m⟩ := ih g1
    obtain ⟨⟨v, k₂⟩, _, _, g2, g3⟩ := serves_bind.1 g2
    obtain ⟨q, rfl, rfl⟩ := serves_pure.1 g3; cases q
    obtain ⟨T', rfl, rfl, -⟩ := did_hashed g2
    exact ⟨T.trans T', rfl, fun z hz => (List.mem_cons.1 hz).elim (· ▸ List.mem_cons_self) fun hz => List.mem_cons_of_mem _ (m z hz)⟩
theorem tidy_forward {m S msg l mv held out goes v} (W : Spots u τ (· ∈ (chainAt' u m msg l).2) false w) (q : noisy false (.inl mv) = false)
    (no : ∀ x B₁ t₁, goes x = false → Go u τ (back ω w mv B) t (x, B₁) t₁ → t₁ = t)
    (g : Did' u τ ω w (forward key i r z k m S msg l mv held out goes) B t (v, k') B' t') : Tidy u k B t k' B' t' := by
  obtain ⟨x, B₁, t₁, g1, g2⟩ := serves_bind.1 g
  have h := hush_serve W (quiet_play q) g1
  rcases did_ite g2 with ⟨-, g2⟩ | ⟨y, g2⟩
  · obtain ⟨⟨d, k₁⟩, B₂, t₂, g2, g3⟩ := serves_bind.1 g2
    obtain ⟨T, -, m⟩ := did_linked g2
    obtain ⟨T', B₃, t₃, g3, g4⟩ := serves_bind.1 g3
    have T₂ := (Tidy.of (hush_serve W (quiet_fetch fun x hx z => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; nofun) g3) (.refl k₁) rfl m).trans
      (tidy_end g4 (.put _ _ _ _) rfl)
    exact .after h (T.trans T₂) fun z hz => (T₂.edits.seen.map _).subset (m z hz)
  · obtain rfl := no x B₁ t₁ (by simpa using y) (serves_play.1 g1)
    exact .after (F := fun _ => False) ⟨h.1, .refl _⟩ (tidy_end g2 (.put _ _ _ _) rfl) nofun
theorem link_digs {m msg l} : Digs u τ (· ∈ (chainAt' u m msg l).2) (linkAt m msg l) := fun _ _ _ g => (linkAt_within g).2
theorem tidy_round1 {msg h v} (g : Did' u τ ω (whereOf key k (.inl ⟨.round1 i r msg b, h⟩)) (round1 key i r z k msg b) B t (v, k') B' t') :
    Tidy u k B t k' B' t' := by
  unfold round1 at g
  split at g
  · exact tidy_end g (.refl _) rfl
  rename_i m named hq
  rcases did_ite g with ⟨-, g⟩ | ⟨-, g⟩
  · exact tidy_end g (.refl _) rfl
  split at g
  · refine tidy_forward ?_ rfl (fun _ _ _ e => ?_) g
    swap; · cases e
    simp only [whereOf, hq]
    exact ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, link_digs, nofun⟩
  · exact tidy_end g (.refl _) rfl
theorem tidy_round2 (hz : k.signers i r = some z) {h v} (g : Did' u τ ω (whereOf key k (.inl ⟨.round2 i r b, h⟩)) (round2 key i r z k b) B t (v, k') B' t') :
    Tidy u k B t k' B' t' := by
  unfold round2 at g
  split at g
  · exact tidy_end g (.refl _) rfl
  rename_i m x hq
  split at g
  · rename_i hp _
    refine tidy_forward ?_ rfl (fun _ _ _ e => ?_) g
    swap; · cases e
    simp only [whereOf, hq, hz, hp]
    exact ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, link_digs, nofun⟩
  · exact tidy_end g (.refl _) rfl
theorem tidy_round3 (hz : k.signers i r = some z) {h v} (g : Did' u τ ω (whereOf key k (.inl ⟨.round3 i r b, h⟩)) (round3 key i r z k b) B t (v, k') B' t') :
    Tidy u k B t k' B' t' := by
  unfold round3 at g
  split at g
  · exact tidy_end g (.refl _) rfl
  rename_i m psi psi' hq
  split at g
  · rename_i hp _
    refine tidy_forward ?_ rfl (fun x _ _ e g => ?_) g
    · simp only [whereOf, hq, hz, hp]
      exact ⟨fun _ _ => .pure _, fun _ => Steady.map link_digs, .pure _, link_digs, nofun⟩
    · cases x with
      | none => exact third_none g
      | some _ => cases e
  · exact tidy_end g (.refl _) rfl
theorem coinAt_calm (x : Inp) : (coinAt k x).Calls (noisy false) 0 ∧ Leaves (fun y => Edits k y.2 ∧ y.2.seen = k.seen) (coinAt k x) := by
  have no : (pure (none, k) : Steps c (Option (Ext Fq) × Notes c)).Calls (noisy false) 0 ∧
      Leaves (fun y => Edits k y.2 ∧ y.2.seen = k.seen) (pure (none, k) : Steps c (Option (Ext Fq) × Notes c)) := ⟨trivial, .refl _, rfl⟩
  have alt {P : Prop} {inst : Decidable P} {p q : Steps c (Option (Ext Fq) × Notes c)}
      (h : p.Calls (noisy false) 0 ∧ Leaves (fun y => Edits k y.2 ∧ y.2.seen = k.seen) p)
      (h' : q.Calls (noisy false) 0 ∧ Leaves (fun y => Edits k y.2 ∧ y.2.seen = k.seen) q) :
      (@ite _ P inst p q).Calls (noisy false) 0 ∧ Leaves (fun y => Edits k y.2 ∧ y.2.seen = k.seen) (@ite _ P inst p q) := by
    by_cases c : P
    · rw [if_pos c]; exact h
    · rw [if_neg c]; exact h'
  have one (y : CoinIn c.p) (l) : ((fun v => (some v, k.list l)) <$> play (c := c) (.coin y)).Calls (noisy false) 0 ∧
      Leaves (fun y : Option (Ext Fq) × Notes c => Edits k y.2 ∧ y.2.seen = k.seen) ((fun v => (some v, k.list l)) <$> play (c := c) (.coin y)) :=
    ⟨(quiet_play rfl).map, leaves_map (P := fun y : Option (Ext Fq) × Notes c => Edits k y.2 ∧ y.2.seen = k.seen) _ (leaves_all _ fun _ => ⟨.list k l, rfl⟩)⟩
  have two {P : Prop} {inst : Decidable P} (y l) := alt (P := P) (inst := inst) (one y l) (q := pure (none, k.list l)) ⟨trivial, .list k l, rfl⟩
  unfold coinAt
  extract_lets d
  generalize unwind _ _ _ = w
  split
  swap; · exact no
  generalize some? _ = r
  cases r with
  | none => exact no
  | some r =>
    refine alt no ?_
    extract_lets k' rid K coin
    generalize trail _ false _ _ _ = y
    generalize trail _ true _ _ _ = y'
    cases y with
    | none => exact no
    | some y =>
      refine alt (one _ _) ?_
      cases y' with
      | none => exact no
      | some y' => exact alt no ⟨Prog.Calls.bind (a := 0) (b := 0) (quiet_play rfl) fun _ => (two _ _).1, leaves_bind_all _ fun _ => (two _ _).2⟩
theorem tidy_stream {x v} (g : Go u τ (streamAt ω key k x B) t ((v, k'), B') t') : Tidy u k B t k' B' t' := by
  have W : Spots u τ (fun _ => False) false (whereOf key k (.inr (.val x))) := ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, .pure _, nofun⟩
  have rd {s : Spot c} (h : (∀ z, s ≠ .dig z) ∧ ∀ r z, s ≠ .hid r (.dig z)) {a b v} (B : Back c) (g : Go u τ (use s) a v b) : Hush (fun _ => False) B a B b :=
    ⟨⟨rfl, rfl⟩, Digs.use h.1 h.2 _ _ _ g⟩
  unfold streamAt at g
  dsimp only at g
  split at g
  · obtain ⟨⟨a, B₁⟩, t₁, g1, g2⟩ := go_bind.1 g
    obtain ⟨s, t₂, g4, g3⟩ := go_bind.1 g2
    obtain ⟨q, rfl⟩ := go_pure.1 g3; cases q
    exact .of ((hush_call W (ω := ω) (x := .inl (.oracle _)) rfl g1).trans (rd (s := .back x) ⟨nofun, nofun⟩ _ g4)) (.refl _) rfl nofun
  · obtain ⟨⟨⟨a, k₁⟩, B₁⟩, t₁, g1, g2⟩ := go_bind.1 g
    obtain ⟨s, t₂, g2, g3⟩ := go_bind.1 g2
    have h := (hush_serve W (coinAt_calm x).1 g1).trans (rd (s := .back x) ⟨nofun, nofun⟩ _ g2)
    obtain ⟨ed, sn⟩ := served_leaves (coinAt_calm x).2 g1
    cases a with
    | some a => obtain ⟨q, rfl⟩ := go_pure.1 g3; cases q; exact .of h ed sn nofun
    | none =>
      obtain ⟨f, g5, q⟩ := go_map.1 g3; cases q
      exact .of (h.trans (rd (s := .front x) ⟨nofun, nofun⟩ _ g5)) (ed.trans { Edits.refl k₁ with
        lists := ⟨List.prefix_rfl, List.suffix_rfl, List.prefix_rfl, List.suffix_rfl, List.suffix_cons _ _⟩ }) sn nofun
end Refine.GyreHelpedBatch.Play.Hashed
