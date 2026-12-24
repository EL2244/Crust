import Refine.MoulinMajorityFull.Proof.ClaimPopsSeq
import Refine.MoulinMajorityFull.Proof.ClaimSourcedLower
import Refine.MoulinMajorityFull.Proof.ClaimSourcedRelay
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β γ : Type}

def Roomy (b b' : Option ℕ) : Prop := ∀ c, b = some c → ∃ c', b' = some c' ∧ c ≤ c'
theorem roomy_refl (b : Option ℕ) : Roomy b b := fun c e => ⟨c, e, le_rfl⟩

theorem ss_mono {Z : Type} {V : Z → Type} :
    ∀ (p : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α) {n n' : ℕ} {b b' : Option ℕ}, SS n b p → n ≤ n' → Roomy b b' → SS n' b' p := by
  intro p
  induction p with
  | ret a => intro n n' b b' _ _ _; trivial
  | draw d k ih => intro n n' b b' h hn hb; exact fun x hx => ih x (h x hx) hn hb
  | ask q k ih =>
    intro n n' b b' h hn hb
    rcases q with x | z
    · cases x with
      | source => exact ⟨h.1.trans hn, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hn 1) (roomy_refl _)⟩
      | wideMask => exact ⟨h.1.trans hn, fun r => ih r (h.2 r) (Nat.sub_le_sub_right hn 1) (roomy_refl _)⟩
      | nonce =>
        obtain ⟨c, hc, hle, hk⟩ := h
        obtain ⟨c', hc', hcc⟩ := hb c hc
        exact ⟨c', hc', hle.trans hcc, fun r => ih r (hk r) hn fun e he => ⟨c' - 64, rfl, by cases he; omega⟩⟩
      | seed =>
        obtain ⟨c, hc, hle, hk⟩ := h
        obtain ⟨c', hc', hcc⟩ := hb c hc
        exact ⟨c', hc', hle.trans hcc, fun r => ih r (hk r) hn fun e he => ⟨c' - 64, rfl, by cases he; omega⟩⟩
      | enc y =>
        obtain ⟨c, hc, hle, hk⟩ := h
        obtain ⟨c', hc', hcc⟩ := hb c hc
        exact ⟨c', hc', hle.trans hcc, fun r => ih r (hk r) hn fun e he => ⟨c' - 32, rfl, by cases he; omega⟩⟩
      | ask f => exact ⟨h.1, fun r => ih r (h.2 r) hn hb⟩
      | _ => exact fun r => ih r (h r) hn hb
    · exact fun r => ih r (h r) hn hb

def SST {Z : Type} {V : Z → Type} : ℕ → Option ℕ → Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α → (α → ℕ → Option ℕ → Prop) → Prop
  | n, b, .ret a, P => P a n b
  | n, b, .draw d k, P => ∀ x ∈ d.support, SST n b (k x) P
  | n, b, .ask (.inr _) k, P => ∀ r, SST n b (k r) P
  | n, _, .ask (.inl .source) k, P => 1 ≤ n ∧ ∀ r, SST (n - 1) (some (2 ^ 25)) (k r) P
  | n, _, .ask (.inl .wideMask) k, P => 1 ≤ n ∧ ∀ r, SST (n - 1) (some (2 ^ 25 - 64)) (k r) P
  | n, b, .ask (.inl .nonce) k, P => ∃ c, b = some c ∧ 64 ≤ c ∧ ∀ r, SST n (some (c - 64)) (k r) P
  | n, b, .ask (.inl .seed) k, P => ∃ c, b = some c ∧ 64 ≤ c ∧ ∀ r, SST n (some (c - 64)) (k r) P
  | n, b, .ask (.inl (.enc _)) k, P => ∃ c, b = some c ∧ 32 ≤ c ∧ ∀ r, SST n (some (c - 32)) (k r) P
  | n, b, .ask (.inl (.ask f)) k, P => isSource (.inr f) = false ∧ ∀ r, SST n b (k r) P
  | n, b, .ask (.inl _) k, P => ∀ r, SST n b (k r) P

theorem sst_bind_ss {Z : Type} {V : Z → Type} :
    ∀ (q : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α) {F : α → Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) β} {n : ℕ} {b : Option ℕ},
      SST n b q (fun a n' b' => SS n' b' (F a)) → SS n b (q.bind F) := by
  intro q
  induction q with
  | ret a => intro F n b h; exact h
  | draw d k ih => intro F n b h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro F n b h
    rcases q with x | z
    · cases x with
      | source => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | wideMask => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | nonce => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | seed => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | enc y => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | ask f => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | _ => exact fun r => ih r (h r)
    · exact fun r => ih r (h r)
theorem sst_mono {Z : Type} {V : Z → Type} :
    ∀ (q : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α) {n : ℕ} {b : Option ℕ} {P P' : α → ℕ → Option ℕ → Prop},
      SST n b q P → (∀ a n' b', P a n' b' → P' a n' b') → SST n b q P' := by
  intro q
  induction q with
  | ret a => intro n b P P' h u; exact u _ _ _ h
  | draw d k ih => intro n b P P' h u; exact fun x hx => ih x (h x hx) u
  | ask q k ih =>
    intro n b P P' h u
    rcases q with x | z
    · cases x with
      | source => exact ⟨h.1, fun r => ih r (h.2 r) u⟩
      | wideMask => exact ⟨h.1, fun r => ih r (h.2 r) u⟩
      | nonce => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r) u⟩
      | seed => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r) u⟩
      | enc y => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r) u⟩
      | ask f => exact ⟨h.1, fun r => ih r (h.2 r) u⟩
      | _ => exact fun r => ih r (h r) u
    · exact fun r => ih r (h r) u

def SSTL : ℕ → Option ℕ → Prog (StepCall G ⊕ SecretCall G) (Beneath G) γ → (γ → ℕ → Option ℕ → Prop) → Prop
  | n, b, .ret a, P => P a n b
  | n, b, .draw d k, P => ∀ x ∈ d.support, SSTL n b (k x) P
  | n, b, .ask (.inl _) k, P => ∀ r, SSTL n b (k r) P
  | n, _, .ask (.inr .source) k, P => 1 ≤ n ∧ ∀ r, SSTL (n - 1) (some (2 ^ 25)) (k r) P
  | n, _, .ask (.inr .wideMask) k, P => 1 ≤ n ∧ ∀ r, SSTL (n - 1) (some (2 ^ 25 - 64)) (k r) P
  | n, b, .ask (.inr .nonce) k, P => ∃ c, b = some c ∧ 64 ≤ c ∧ ∀ r, SSTL n (some (c - 64)) (k r) P
  | n, b, .ask (.inr .seed) k, P => ∃ c, b = some c ∧ 64 ≤ c ∧ ∀ r, SSTL n (some (c - 64)) (k r) P
  | n, b, .ask (.inr (.enc _)) k, P => ∃ c, b = some c ∧ 32 ≤ c ∧ ∀ r, SSTL n (some (c - 32)) (k r) P
  | n, b, .ask (.inr (.ask f)) k, P => isSource (.inr f) = false ∧ ∀ r, SSTL n b (k r) P
  | n, b, .ask (.inr _) k, P => ∀ r, SSTL n b (k r) P

theorem sst_side_bind {Z : Type} {V : Z → Type} :
    ∀ (q : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α) {F : α → Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) β} {n : ℕ} {b : Option ℕ}
      {P : β → ℕ → Option ℕ → Prop}, AsksOnly (fun q => ∃ z, q = .inr z) q → (∀ a, SST n b (F a) P) → SST n b (q.bind F) P := by
  intro q
  induction q with
  | ret a => intro F n b P _ h; exact h a
  | draw d k ih => intro F n b P hq h; exact fun x _ => ih x (hq x) h
  | ask q k ih =>
    intro F n b P hq h
    obtain ⟨z, rfl⟩ := hq.1
    exact fun r => ih r (hq.2 r) h
theorem core_bare_side (last : LayerOutput G β → State G → X Bool) (x : StepCall G) (z : GameState G) :
    AsksOnly (fun q => ∃ y, q = .inr y) (((core last).inner Nothing) (.inl (.inl x)) z) := by
  show AsksOnly _ (right ((x.answer z).via fun y => .ask (.inr y) .ret))
  rw [right_eq_via]
  refine asksOnly_via _ _ (asksOnly_via (o' := fun q : SecretCall G ⊕ Ora => ∃ y, q = Sum.inr y) _ _ (asksOnly_true _) fun y _ => ⟨⟨y, rfl⟩, fun _ => trivial⟩) fun q hq => ?_
  obtain ⟨y, rfl⟩ := hq
  exact ⟨⟨_, rfl⟩, fun _ => trivial⟩

theorem core_sec (last : LayerOutput G β → State G → X Bool) (x : SecretCall G) (z : GameState G) :
    ((core last).inner Nothing) (.inl (.inr x)) z = .ask (.inl x) fun y => .ret (y, z) := rfl

theorem sstl_core (last : LayerOutput G β → State G → X Bool) :
    ∀ (p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) γ) (z : GameState G) {n : ℕ} {b : Option ℕ} {P : γ → ℕ → Option ℕ → Prop},
      SSTL n b p P → SST n b ((p.via fun y => .ask (.inl y) .ret).serve ((core last).inner Nothing) z)
        (fun r n' b' => P r.1 n' b') := by
  intro p
  induction p with
  | ret a => intro z n b P h; exact h
  | draw d k ih => intro z n b P h; exact fun x hx => ih x z (h x hx)
  | ask q k ih =>
    intro z n b P h
    rcases q with y | x
    · show SST n b ((((core last).inner Nothing) (.inl (.inl y)) z).bind fun r => ((k r.1).via _).serve _ r.2) _
      exact sst_side_bind _ (core_bare_side last y z) fun r => ih r.1 r.2 (h r.1)
    · show SST n b ((((core last).inner Nothing) (.inl (.inr x)) z).bind fun r => ((k r.1).via _).serve _ r.2) _
      rw [core_sec]
      cases x with
      | source => exact ⟨h.1, fun r => ih r z (h.2 r)⟩
      | wideMask => exact ⟨h.1, fun r => ih r z (h.2 r)⟩
      | nonce => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r z (hk r)⟩
      | seed => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r z (hk r)⟩
      | enc y => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r z (hk r)⟩
      | ask f => exact ⟨h.1, fun r => ih r z (h.2 r)⟩
      | _ => exact fun r => ih r z (h r)

theorem sstl_bind : ∀ (p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) γ) {f : γ → Prog (StepCall G ⊕ SecretCall G) (Beneath G) β} {n : ℕ}
    {b : Option ℕ} {P : β → ℕ → Option ℕ → Prop},
    SSTL n b p (fun a n' b' => SSTL n' b' (f a) P) → SSTL n b (p.bind f) P := by
  intro p
  induction p with
  | ret a => intro f n b P h; exact h
  | draw d k ih => intro f n b P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro f n b P h
    rcases q with y | x
    · exact fun r => ih r (h r)
    · cases x with
      | source => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | wideMask => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | nonce => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | seed => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | enc y => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | ask f => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | _ => exact fun r => ih r (h r)

def QuietL : StepCall G ⊕ SecretCall G → Prop
  | .inl _ => True
  | .inr x => x.kept = true ∧ x ≠ .wideMask
theorem sstl_quiet : ∀ (p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) γ) {n : ℕ} {b : Option ℕ} {P : γ → ℕ → Option ℕ → Prop},
    AsksOnly QuietL p → (∀ a, P a n b) → SSTL n b p P := by
  intro p
  induction p with
  | ret a => intro n b P _ h; exact h a
  | draw d k ih => intro n b P hp h; exact fun x _ => ih x (hp x) h
  | ask q k ih =>
    intro n b P hp h
    rcases q with y | x
    · exact fun r => ih r (hp.2 r) h
    · obtain ⟨hk, hw⟩ := hp.1
      cases x with
      | onlinePad _ _ _ => exact fun r => ih r (hp.2 r) h
      | draws _ _ => exact fun r => ih r (hp.2 r) h
      | dither _ _ _ => exact fun r => ih r (hp.2 r) h
      | disclose _ _ => exact fun r => ih r (hp.2 r) h
      | wideMask => exact absurd rfl hw
      | _ => exact absurd hk (by simp [SecretCall.kept])

theorem asksOnly_seq {Q : Type} {R : Q → Type} {ok : Q → Prop} {p : Prog Q R (α → β)} {q : Prog Q R α}
    (hp : AsksOnly ok p) (hq : AsksOnly ok q) : AsksOnly ok (p <*> q) :=
  asksOnly_bind _ _ hp fun _ => asksOnly_map _ hq
theorem qL_bare (x : StepCall G) : AsksOnly QuietL (bare x) := ⟨trivial, fun _ => trivial⟩
theorem qL_arc (l : Link G) (o i j : Party G) : AsksOnly QuietL (l.streamsFor o i j) := by
  unfold Link.streamsFor
  refine asksOnly_bind _ _ (asksOnly_mapM _ fun u => asksOnly_seq (asksOnly_map _ ?_) ?_) fun _ => trivial
  all_goals
    dsimp only
    split_ifs
    all_goals first | exact ⟨⟨rfl, by simp⟩, fun _ => trivial⟩ | trivial
theorem qL_showSeeds (ideal : Bool) (l : Link G) (c : List ℕ) (d : ℕ → Pair) : AsksOnly QuietL (l.discloseSeeds ideal c d) :=
  asksOnly_map _ (asksOnly_mapM _ fun _ => ⟨⟨rfl, by simp⟩, fun _ => trivial⟩)
theorem qL_showKeys (ideal : Bool) (l : Link G) (keys : Party G → PairStreams × PairStreams) : AsksOnly QuietL (l.discloseKeys ideal keys) :=
  asksOnly_map _ (asksOnly_mapM _ fun _ => ⟨⟨rfl, by simp⟩, fun _ => trivial⟩)

theorem vault_call (v : Vault G) {k : v.Reply → Prog (Vault G) Vault.Reply α} {n : ℕ} {b : Option ℕ} (h : SSV n b (.ask v k)) :
    SSTL n b (v.answer false) (fun r n' b' => ∃ n0 b0, SSV n0 b0 (k r) ∧ n0 ≤ n' ∧ Roomy b0 b') := by
  have quiet0 : ∀ (p : Prog (StepCall G ⊕ SecretCall G) (Beneath G) v.Reply), AsksOnly QuietL p → (∀ r, SSV n b (k r)) →
      SSTL n b p (fun r n' b' => ∃ n0 b0, SSV n0 b0 (k r) ∧ n0 ≤ n' ∧ Roomy b0 b') :=
    fun p hp hk => sstl_quiet _ hp fun r => ⟨n, b, hk r, le_rfl, roomy_refl _⟩
  cases v with
  | ora z => exact quiet0 _ (qL_bare _) h
  | count => exact quiet0 _ (asksOnly_map _ (qL_bare _)) h
  | look => exact quiet0 _ (asksOnly_map _ (qL_bare _)) h
  | start j t => exact quiet0 _ (qL_bare _) h
  | sign c ts msg => exact quiet0 _ (qL_bare _) h
  | abort l =>
    refine quiet0 _ ?_ h
    simp only [Vault.answer]
    split
    · refine asksOnly_bind _ _ (qL_bare _) fun y => ?_
      split
      · exact asksOnly_seq (asksOnly_map _ (qL_showSeeds _ _ _ _)) (qL_showKeys _ _ _)
      · trivial
    · trivial
  | audit l b' => exact quiet0 _ (qL_showSeeds _ _ _ _) h
  | step l r p =>
    obtain ⟨hn, hk⟩ := h
    have post : ∀ (s : Response G) (n' : ℕ) (b' : Option ℕ), n - 1 ≤ n' → Roomy (b.map (min · (2 ^ 25 - 64))) b' →
        ∃ n0 b0, SSV n0 b0 (k s) ∧ n0 ≤ n' ∧ Roomy b0 b' := fun s n' b' h1 h2 => ⟨_, _, hk s, h1, h2⟩
    have room : Roomy (b.map (min · (2 ^ 25 - 64))) b := fun c e => by
      rcases b with _ | c'
      · cases e
      · cases e; exact ⟨c', rfl, min_le_left _ _⟩
    have roomW : Roomy (b.map (min · (2 ^ 25 - 64))) (some (2 ^ 25 - 64)) := fun c e => by
      rcases b with _ | c'
      · cases e
      · cases e; exact ⟨2 ^ 25 - 64, rfl, min_le_right _ _⟩
    simp only [Vault.answer]
    rcases l.runBelow with e | e
    · refine sstl_bind _ (sstl_quiet _ (asksOnly_mapM _ fun j => asksOnly_seq (asksOnly_map _ (qL_arc _ _ _ _)) (qL_arc _ _ _ _))
        fun named => ?_)
      split_ifs
      all_goals refine sstl_bind _ (sstl_quiet _ ?_ fun d => ?_)
      all_goals first
        | exact asksOnly_mapM _ fun _ => ⟨⟨rfl, by simp⟩, fun _ => trivial⟩
        | trivial
        | exact ⟨hn, fun w => sstl_quiet _ (qL_bare _) fun s => post s _ _ le_rfl roomW⟩
        | exact sstl_quiet _ (qL_bare _) fun s => post s _ _ (Nat.sub_le _ _) room
    · exact sstl_quiet _ (qL_bare _) fun s => post s _ _ (Nat.sub_le _ _) room
  | sec x free =>
    show SSTL n b (.ask (.inr x) .ret) _
    cases x with
    | source => exact ⟨h.1, fun r => ⟨_, _, h.2 r, le_rfl, roomy_refl _⟩⟩
    | nonce => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ⟨_, _, hk r, le_rfl, roomy_refl _⟩⟩
    | seed => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ⟨_, _, hk r, le_rfl, roomy_refl _⟩⟩
    | enc y => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ⟨_, _, hk r, le_rfl, roomy_refl _⟩⟩
    | ask f => exact ⟨h.1, fun r => ⟨_, _, h.2 r, le_rfl, roomy_refl _⟩⟩
    | wideMask => exact absurd free (by simp [SecretCall.kept])
    | _ => exact fun r => ⟨_, _, h r, le_rfl, roomy_refl _⟩

theorem sst_bind {Z : Type} {V : Z → Type} :
    ∀ (q : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α) {F : α → Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) β} {n : ℕ} {b : Option ℕ}
      {P : β → ℕ → Option ℕ → Prop}, SST n b q (fun a n' b' => SST n' b' (F a) P) → SST n b (q.bind F) P := by
  intro q
  induction q with
  | ret a => intro F n b P h; exact h
  | draw d k ih => intro F n b P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro F n b P h
    rcases q with x | z
    · cases x with
      | source => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | wideMask => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | nonce => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | seed => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | enc y => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | ask f => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | _ => exact fun r => ih r (h r)
    · exact fun r => ih r (h r)
theorem sst_map {Z : Type} {V : Z → Type} (f : α → β) (q : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α) {n : ℕ} {b : Option ℕ}
    {P : β → ℕ → Option ℕ → Prop} (h : SST n b q fun a n' b' => P (f a) n' b') : SST n b (f <$> q) P :=
  sst_bind q (sst_mono q h fun _ _ _ e => e)
theorem sst_right {Z Z₀ : Type} {V : Z → Type} {V₀ : Z₀ → Type} :
    ∀ (q : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α) {n : ℕ} {b : Option ℕ} {P : α → ℕ → Option ℕ → Prop},
      SST n b q P → SST n b (right (V₀ := V₀) q) P := by
  intro q
  rw [show ∀ q : Prog (SecretCall G ⊕ Z) (Two SecretCall.Reply V) α, right (V₀ := V₀) q = q.via (rightH V₀) from fun q => right_eq_via q]
  induction q with
  | ret a => intro n b P h; exact h
  | draw d k ih => intro n b P h; exact fun x hx => ih x (h x hx)
  | ask q k ih =>
    intro n b P h
    rcases q with x | z
    · cases x with
      | source => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | wideMask => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | nonce => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | seed => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | enc y => obtain ⟨c, hc, hle, hk⟩ := h; exact ⟨c, hc, hle, fun r => ih r (hk r)⟩
      | ask f => exact ⟨h.1, fun r => ih r (h.2 r)⟩
      | _ => exact fun r => ih r (h r)
    · exact fun r => ih r (h r)

theorem vc_serve_of (last : LayerOutput G β → State G → X Bool) :
    ∀ (p : Prog (Vault G) Vault.Reply α) (n : ℕ) (b : Option ℕ) (t : ((vault false _ (LayerOutput G β)).comp (core last)).σ),
      SSV n b p → SS n b ((p.via fun y => .ask (.inl y) .ret).serve
        (((vault false _ (LayerOutput G β)).comp (core last)).inner Nothing) t) := by
  intro p
  induction p with
  | ret a => intro n b t _; trivial
  | draw d k ih => intro n b t h; exact fun x hx => ih x n b t (h x hx)
  | ask v k ih =>
    intro n b t h
    refine sst_bind_ss _ (sst_right _ ?_)
    refine sst_map _ _ ?_
    have e : (vault false (Party G → Bytes) (LayerOutput G β)).host v t.1 =
        (fun a => (a, t.1)) <$> ((v.answer false).via fun y => .ask (.inl y) .ret) := rfl
    rw [e, serve_map']
    refine sst_map _ _ ?_
    refine sst_mono _ (sstl_core last (v.answer false) t.2 (vault_call v h)) fun r n' b' ⟨n0, b0, hs, hn, hb⟩ => ?_
    exact ss_mono _ (ih r.1 n0 b0 _ hs) hn hb
end Refine.MoulinMajorityFull
