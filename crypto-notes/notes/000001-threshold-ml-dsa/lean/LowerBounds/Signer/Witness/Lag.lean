import LowerBounds.Signer.Proof.Lag
import LowerBounds.Signer.Proof.Delays
/-! # Witnesses for the bounds on the lag

A toy signer with `r` openings that starts on finality meets all premises, and signs after `r` delays, so both bounds
are met with equality up to four ticks. A second toy also carries signatures in payloads and takes them from there. A
third has shares that ride on the votes to finalize, and signs due blocks alone. At `f = 1` it never signs off the chain
and has no lag, so the weaker form of part (a) needs `f ≥ 2`. At `f ≥ 2` it leaves the chain in each view that is due. -/
noncomputable section
namespace LowerBounds.Signer.Lag.Witness
open Classical Finset Proof

variable {P Pay α : Type}

/-- A signer that keeps what other parties have said, and says to all what `say` gives. What `takes` reads from the
Simplex state counts as said by all. -/
abbrev collect (pay : Set (P × α) → Block Pay → Pay) (say : Node P Pay → Set (P × α) → Set α)
    (takes : Node P Pay → Set α) (holds : Set (P × α) → Block Pay → Prop) : Design P Pay where
  S := Set (P × α)
  M := Set α
  pay _ s _ c := pay s c
  step p _ n inb s :=
    let s' := s ∪ {e | (e.1 ≠ p ∧ ∃ u m, inb u e.1 = some m ∧ e.2 ∈ m) ∨ e.2 ∈ takes n}
    (s', fun _ => some (say n s'))
  holds := holds

section Collect
variable {R : Simplex P} {pay : Set (P × α) → Block Pay → Pay} {say : Node P Pay → Set (P × α) → Set α}
  {takes : Node P Pay → Set α} {holds : Set (P × α) → Block Pay → Prop} {A : Adversary P Pay}

variable (R pay say takes holds A) in
/-- What a party says in a tick. -/
def said (u : ℕ) (a : P) : Set α :=
  say (nd R (collect pay say takes holds) A (fun _ => ∅) (u + 1) a)
    (st R (collect pay say takes holds) A (fun _ => ∅) (u + 1) a).2

theorem pk_said {u : ℕ} {a d : P} (ha : a ∉ A.bad) :
    (pk R (collect pay say takes holds) A (fun _ => ∅) u a d).2 = some (said R pay say takes holds A u a) := by
  rw [pk_msg, if_pos fun h => absurd h ha, out_msg, said, st_snd]

theorem pk_say {u : ℕ} {a d : P} {m} (h : (pk R (collect pay say takes holds) A (fun _ => ∅) u a d).2 = some m) :
    m = said R pay say takes holds A u a := by
  rw [pk_msg] at h
  split_ifs at h
  rw [out_msg] at h
  rw [said, st_snd]
  exact (Option.some.inj h).symm

theorem st_arrives {t : ℕ} {p a : P} {x : α}
    (h : (a, x) ∈ (state R (collect pay say takes holds) A (fun _ => ∅) t p).2) :
    (a, x) ∈ ((run R (collect pay say takes holds) A (fun _ => ∅) t).st p).2 ∨
      (∃ u m, a ≠ p ∧ A.net u a p = t ∧ ((run R (collect pay say takes holds) A (fun _ => ∅) t).sent u a p).2 = some m ∧
        x ∈ m) ∨ x ∈ takes (state R (collect pay say takes holds) A (fun _ => ∅) t p).1 := by
  change _ ∈ (st R (collect pay say takes holds) A (fun _ => ∅) (t + 1) p).2 at h
  rw [st_snd] at h
  rcases h with h | ⟨h1, u, m, h2, h3⟩ | h
  · exact .inl h
  · obtain ⟨h4, h5⟩ := inbox_msg h2
    exact .inr (.inl ⟨u, m, h1, h4, by rw [sent_eq _ _ _ _ u t (h4 ▸ A.later u a p)]; exact h5, h3⟩)
  · exact .inr (.inr h)

theorem st_said {t : ℕ} {p a : P} {x : α} (h : (a, x) ∈ (st R (collect pay say takes holds) A (fun _ => ∅) t p).2) :
    (a ≠ p ∧ (a ∉ A.bad → ∃ u, A.net u a p < t ∧ x ∈ said R pay say takes holds A u a)) ∨
      ∃ u < t, x ∈ takes (nd R (collect pay say takes holds) A (fun _ => ∅) (u + 1) p) := by
  induction t with
  | zero => exact h.elim
  | succ t ih =>
    rw [st_snd] at h
    rcases h with h | ⟨h1, u, m, h2, h3⟩ | h
    · exact (ih h).imp (fun h => ⟨h.1, fun ha => let ⟨u, h1, h2⟩ := h.2 ha; ⟨u, by omega, h2⟩⟩)
        fun ⟨u, h1, h2⟩ => ⟨u, by omega, h2⟩
    · refine .inl ⟨h1, fun ha => ⟨u, by have := (inbox_msg h2).1; simp only at this; omega, ?_⟩⟩
      have := (inbox_msg h2).2
      rw [pk_said ha] at this
      cases this; exact h3
    · exact .inr ⟨t, Nat.lt_succ_self _, h⟩

theorem cp_said {t : ℕ} {p a : P} {x : α} (h : (a, x) ∈ (cp R (collect pay say takes holds) A (fun _ => ∅) t p).2) :
    (a ≠ p ∧ (a ∉ A.bad → ∃ u, x ∈ said R pay say takes holds A u a)) ∨
      ∃ u, x ∈ takes (cp R (collect pay say takes holds) A (fun _ => ∅) u p).1 := by
  induction t with
  | zero => exact h.elim
  | succ t ih =>
    have h' := h
    rw [cp_succ] at h
    rcases h with h | ⟨h1, u, m, h2, h3⟩ | h
    · exact ih h
    · refine .inl ⟨h1, fun ha => ⟨u, ?_⟩⟩
      simp only [arr] at h2
      split_ifs at h2
      · rw [pk_said ha] at h2
        cases h2; exact h3
      · cases h2
    · exact .inr ⟨t + 1, by rw [cp_succ]; exact h⟩

theorem said_st {t u : ℕ} {p a : P} {x : α} (hp : p ∉ A.bad) (ha : a ∉ A.bad) (hn : a ≠ p) (ht : A.net u a p ≤ t)
    (h : x ∈ said R pay say takes holds A u a) :
    (a, x) ∈ (st R (collect pay say takes holds) A (fun _ => ∅) (t + 1) p).2 := by
  induction t, ht using Nat.le_induction with
  | base =>
    rw [st_snd]
    exact .inr (.inl ⟨hn, u, _, by simp only [inbox, arr, hp, false_and, if_false, if_true]; exact pk_said ha, h⟩)
  | succ t _ ih => rw [st_snd]; exact .inl ih

end Collect

/-- Points of opening `k` on `b` from `f + 1` other parties. -/
def Enough (f : ℕ) (s : Set (P × Block Pay × ℕ)) (b : Block Pay) (k : ℕ) : Prop :=
  ∃ Q : Finset P, f + 1 ≤ #Q ∧ ∀ q ∈ Q, (q, b, k) ∈ s

theorem Enough.one {f : ℕ} {s : Set (P × Block Pay × ℕ)} {b k} (h : Enough f s b k) {B : Finset P} (hB : #B ≤ f) :
    ∃ q ∉ B, (q, b, k) ∈ s :=
  let ⟨Q, c, hQ⟩ := h
  let ⟨q, hq, hn⟩ := exists_mem_notMem_of_card_lt_card (s := B) (t := Q) (by omega)
  ⟨q, hn, hQ q hq⟩

/-- The points that a party of the toy signers gives. -/
def points (R : Simplex P) (n : Node P Pay) (s : Set (P × Block Pay × ℕ)) : Set (Block Pay × ℕ) :=
  {x | x.2 = 1 ∧ R.Quorum n.seen (.finalize x.1) ∨ ∃ k, x.2 = k + 2 ∧ Enough R.f s x.1 (k + 1)}

theorem points_block {R : Simplex P} {n : Node P Pay} {s b} (h : (b, 1) ∈ points R n s) : Knows n b := by
  rcases h with ⟨_, h⟩ | ⟨k, h, _⟩
  · obtain ⟨q, hq⟩ := Quorum.exists h
    exact ⟨q, b, below_refl b, .inr (.inr hq)⟩
  · simp at h

theorem points_next {R : Simplex P} {n : Node P Pay} {s b k} (h : (b, k + 2) ∈ points R n s) :
    ∃ q, (q, b, k + 1) ∈ s := by
  rcases h with ⟨h, _⟩ | ⟨j, h, h'⟩
  · simp at h
  · obtain rfl : k = j := by simpa using h
    exact let ⟨q, _, hq⟩ := h'.one (B := ∅) (by simp); ⟨q, hq⟩

theorem points_makes {R : Simplex P} {n : Node P Pay} {s b k} (h : (b, k + 1) ∈ points R n s) :
    if k = 0 then Knows n b else ∃ q, (q, b, k) ∈ s := by
  cases k with
  | zero => exact points_block h
  | succ k => exact points_next h

/-- A party gives its point of opening 1 when it sees the block final, and of each later opening after the one before. -/
abbrev waits (R : Simplex P) (r : ℕ) : Design P Unit :=
  collect (fun _ _ => ()) (points R) (fun _ => ∅) fun s b => Enough R.f s b r

/-- The toy signer has `r` openings. -/
def waits_openings (R : Simplex P) (r : ℕ) (A : Adversary P Unit) (b : Block Unit) :
    Openings R (waits R r) A (fun _ => ∅) b r where
  point m k := (b, k) ∈ m
  carries _ _ := False
  got s k := ∃ a, (a, b, k) ∈ s
  start _ _ h := let ⟨_, h⟩ := h; h
  arrives t p k := fun ⟨a, h⟩ => (st_arrives h).imp (fun h => ⟨a, h⟩)
    (Or.imp (fun ⟨u, m, h⟩ => ⟨u, a, m, h⟩) False.elim)
  makes t p d k := by
    rintro q (⟨m, h1, h2⟩ | ⟨_, _, _, _, h⟩)
    · rw [pk_say h1] at h2; exact points_makes h2
    · exact h.elim
  last t p h := let ⟨q, _, hq⟩ := h.one (B := ∅) (by simp); ⟨q, hq⟩

/-- So the premise on openings can be met, under each adversary and for each block. -/
theorem waits_meets (R : Simplex P) (r : ℕ) (A : Adversary P Unit) (b : Block Unit) :
    Nonempty (Openings R (waits R r) A (fun _ => ∅) b r) := ⟨waits_openings R r A b⟩

theorem said_final {R : Simplex P} {r : ℕ} {A : Adversary P Unit} (hA : #A.bad ≤ R.f) (b : Block Unit) (k : ℕ) :
    ∀ u a, a ∉ A.bad → (b, k) ∈ said R (fun _ _ => ()) (points R) (fun _ => ∅) (fun s b => Enough R.f s b r) A u a →
      ∃ v, Final R (waits R r) A (fun _ => ∅) v b := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rintro u a ha (⟨_, h⟩ | ⟨j, rfl, h⟩)
    · exact ⟨u, b, below_refl b, a, ha, h⟩
    · obtain ⟨q, hn, hq⟩ := h.one hA
      obtain ⟨v, _, h⟩ := ((st_said hq).resolve_right fun ⟨_, _, h⟩ => h).2 hn
      exact ih (j + 1) (by simp) v q hn h

/-- The toy signer signs final blocks alone, under each adversary. -/
theorem waits_final (R : Simplex P) (r : ℕ) (A : Adversary P Unit) (hA : #A.bad ≤ R.f) :
    FinalAlone R (waits R r) A fun _ => ∅ := by
  rintro g _ t b h
  obtain ⟨q, hn, hq⟩ := h.one hA
  obtain ⟨v, h⟩ := ((cp_said hq).resolve_right fun ⟨_, h⟩ => h).2 hn
  exact said_final hA b r v q hn h

/-- With instant links the toy signer has the signature in tick `t₀ + rΔ + 5`, after each past. With one opening this
is before tick `t₀ + 2Δ + 1` once `Δ > 4`, so the bound for two openings needs its premise. -/
theorem waits_instant [Fintype P] (E : Past P) (R : Simplex P) (Δ : ℕ) (hΔ : 0 < Δ) (r : ℕ) (tell : ℕ → P → P → Prop)
    (a : Block Unit) (hN : Fintype.card P = 3 * R.f + 1) (hf : 1 ≤ R.f) (h2 : 2 ≤ Δ) (hT : 3 ≤ R.T) (hr : 1 ≤ r)
    (hE : Enters E R (waits R r) (E.play {R.lead E.v} tell) (fun _ => ∅) a) (g : P) (hg : g ≠ R.lead E.v) :
    (waits R r).holds (state R (waits R r) (instant E Δ hΔ (R.lead E.v) tell) (fun _ => ∅) (E.t + r * Δ + 5) g).2
      (.mk E.v a ()) := by
  have step : ∀ k u t, E.t ≤ u → u + Δ = t → (∀ q ≠ R.lead E.v, (Block.mk E.v a (), k) ∈
      said R (fun _ _ => ()) (points R) (fun _ => ∅) (fun s b => Enough R.f s b r)
        (instant E Δ hΔ (R.lead E.v) tell) u q) → ∀ p ≠ R.lead E.v, Enough R.f
        (st R (waits R r) (instant E Δ hΔ (R.lead E.v) tell) (fun _ => ∅) (t + 1) p).2 (.mk E.v a ()) k := by
    intro k u t hu ht h p hp
    refine ⟨(univ.erase (R.lead E.v)).erase p, ?_, fun q hq => ?_⟩
    · rw [card_erase_of_mem (by simpa), card_erase_of_mem (mem_univ _), card_univ]; omega
    · have h3 := ne_of_mem_erase (mem_of_mem_erase hq)
      exact said_st (fun h => hp (mem_singleton.1 h)) (fun h => h3 (mem_singleton.1 h)) (ne_of_mem_erase hq)
        (by rw [instant_net hu, if_neg (not_or.2 ⟨h3, hp⟩)]; omega) (h q h3)
  have all : ∀ k, ∀ q ≠ R.lead E.v, (Block.mk E.v a (), k + 1) ∈
      said R (fun _ _ => ()) (points R) (fun _ => ∅) (fun s b => Enough R.f s b r)
        (instant E Δ hΔ (R.lead E.v) tell) (E.t + k * Δ + 5) q := fun k => by
    induction k with
    | zero =>
      refine fun q _ => .inl ⟨rfl, ?_⟩
      rw [Nat.zero_mul, Nat.add_zero]
      exact seen_instant (D := waits R r) hN hf h2 hT rfl (instant_entry (by omega) hE) q
    | succ k ih => exact fun q hq => .inr ⟨k, rfl, step _ _ _ (by omega) (by ring) ih q hq⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact step _ _ _ (by omega) (by ring) (all k) g hg

/-- A number that names a block. -/
def code : Block ℕ → ℕ
  | .genesis => 0
  | .mk v a x => Nat.pair v (Nat.pair (code a) x) + 1

theorem code_inj : ∀ {b c : Block ℕ}, code b = code c → b = c
  | .genesis, .genesis, _ => rfl
  | .genesis, .mk .., h | .mk .., .genesis, h => by simp [code] at h
  | .mk .., .mk .., h => by
    simp only [code, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    rw [h.1, code_inj h.2.1, h.2.2]

/-- The payload `code b + 1` stands for the signature on `b`. A leader that holds the signature on the parent puts it
into its proposal. -/
def carry (f r : ℕ) (s : Set (P × Block ℕ × ℕ)) (c : Block ℕ) : ℕ :=
  if Enough f s c r ∧ ∃ q, (q, c, r - 1) ∈ s then code c + 1 else 0

theorem carry_eq {f r : ℕ} {s : Set (P × Block ℕ × ℕ)} {b c : Block ℕ} (h : carry f r s c = code b + 1) :
    b = c ∧ Enough f s c r ∧ ∃ q, (q, c, r - 1) ∈ s := by
  unfold carry at h
  split_ifs at h with h1
  exact ⟨code_inj (by omega), h1⟩

/-- The signatures in the payloads of blocks with `2f + 1` votes to finalize. -/
def taken (R : Simplex P) (r : ℕ) (n : Node P ℕ) : Set (Block ℕ × ℕ) :=
  {x | x.2 = r ∧ ∃ w c, R.Quorum n.seen (.finalize (.mk w c (code x.1 + 1)))}

/-- The toy signer that also carries signatures in payloads, and takes them from there. -/
abbrev reads (R : Simplex P) (r : ℕ) : Design P ℕ :=
  collect (carry R.f r) (points R) (taken R r) fun s b => Enough R.f s b r

/-- It has `r` openings if the adversary adds no proposal, and payloads carry values of the last. -/
def reads_openings (R : Simplex P) (r : ℕ) (A : Adversary P ℕ) (hp : ∀ t p d n, (A.extra t p d n).props = ∅)
    (b : Block ℕ) (hb : b ≠ .genesis) : Openings R (reads R r) A (fun _ => ∅) b r where
  point m k := (b, k) ∈ m
  carries x k := k = r ∧ x = code b + 1
  got s k := ∃ a, (a, b, k) ∈ s
  start _ _ h := let ⟨_, h⟩ := h; h
  arrives t p k := fun ⟨a, h⟩ => (st_arrives h).imp (fun h => ⟨a, h⟩) (Or.imp (fun ⟨u, m, h⟩ => ⟨u, a, m, h⟩)
    fun ⟨h, w, c, h'⟩ => let ⟨q, hq⟩ := Quorum.exists h'; ⟨w, c, _, ⟨q, _, below_refl _, .inr (.inr hq)⟩, h, rfl⟩)
  makes t p d k := by
    rintro q (⟨m, h1, h2⟩ | ⟨w, c, x, h1, rfl, rfl⟩)
    · rw [pk_say h1] at h2; exact points_makes h2
    · rcases (pk_props _ _ _ _ _ _ _ _).1 h1 with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨-, -, h3⟩ := Block.mk.inj (sx_propose.1 h).2.2
        obtain ⟨h4, _, y, h5⟩ := carry_eq h3.symm
        rw [← h4] at h5
        split_ifs
        · rcases (parent_cases (R := R) _).elim .inl fun e => e.2.1 with e | e
          · exact absurd (h4.trans e) hb
          · obtain ⟨z, hz⟩ := Quorum.exists e
            exact ⟨z, _, h4 ▸ below_refl _, .inr (.inl hz)⟩
        · refine ⟨y, ?_⟩
          change _ ∈ (st R (reads R (k + 1)) A (fun _ => ∅) (t + 1) p).2
          rw [st_snd]; exact .inl h5
      · rw [hp] at h; exact h.elim
  last t p h := let ⟨q, _, hq⟩ := h.one (B := ∅) (by simp); ⟨q, hq⟩

/-- So a signer that reads signatures from payloads meets the premise on openings in the written run. -/
theorem reads_meets (E : Past P) (R : Simplex P) (r Δ : ℕ) (hΔ : 0 < Δ) (l : P) (tell : ℕ → P → P → Prop) (w : ℕ)
    (a : Block ℕ) (x : ℕ) : ∃ O : Openings R (reads R r) (instant E Δ hΔ l tell) (fun _ => ∅) (.mk w a x) r,
      O.carries (code (.mk w a x) + 1) r :=
  ⟨reads_openings R r _ (fun _ _ _ _ => rfl) _ nofun, rfl, rfl⟩

/-- The votes name only blocks that the party has received. -/
def Received (n : Node P Pay) (votes : Set (P × Vote Pay)) : Prop :=
  ∀ x c, (x, .notarize c) ∈ votes ∨ (x, .finalize c) ∈ votes →
    ∃ y, (y, c) ∈ n.props ∨ (y, .notarize c) ∈ n.seen ∨ (y, .finalize c) ∈ n.seen

theorem reads_final_of {R : Simplex P} {r : ℕ} {A : Adversary P ℕ} (hA : #A.bad ≤ R.f)
    (hp : ∀ t p d n, (A.extra t p d n).props = ∅) (hv : ∀ t p d n, Received n (A.extra t p d n).votes)
    (hf : ∀ t p n, Received n (A.fake t p n)) : FinalAlone R (reads R r) A fun _ => ∅ := by
  let good : Block ℕ → Prop := fun b => ∃ u, Final R (reads R r) A (fun _ => ∅) u b
  let ok : Block ℕ → Prop := fun c => ∀ w c' b, c = .mk w c' (code b + 1) → good b
  have key : ∀ t, (∀ q d c, c ∈ (pk R (reads R r) A (fun _ => ∅) t q d).1.props → ok c) ∧
      (∀ q d x c, (x, .notarize c) ∈ (pk R (reads R r) A (fun _ => ∅) t q d).1.votes ∨
        (x, .finalize c) ∈ (pk R (reads R r) A (fun _ => ∅) t q d).1.votes → ok c) ∧
      ∀ q ∉ A.bad, ∀ b k, (b, k) ∈ said R (carry R.f r) (points R) (taken R r) (fun s b => Enough R.f s b r) A t q →
        good b := fun t => by
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      have seen : ∀ s ≤ t + 1, ∀ p x c, (x, .notarize c) ∈ (nd R (reads R r) A (fun _ => ∅) s p).seen ∨
          (x, .finalize c) ∈ (nd R (reads R r) A (fun _ => ∅) s p).seen → ok c := by
        rintro s hs p x c (h | h) <;> obtain ⟨u, q, h1, h2⟩ := seen_from h <;> have := A.later u q p
        · exact (ih u (by omega)).2.1 q p x c (.inl h2)
        · exact (ih u (by omega)).2.1 q p x c (.inr h2)
      have props : ∀ p x c, (x, c) ∈ (nd R (reads R r) A (fun _ => ∅) (t + 1) p).props → ok c := fun p x c h => by
        obtain ⟨u, h1, h2⟩ := props_from h
        have := A.later u x p
        simp only at h1
        exact (ih u (by omega)).1 x p c h2
      have state : ∀ s ≤ t + 1, ∀ p b k, Enough R.f (st R (reads R r) A (fun _ => ∅) s p).2 b k → good b :=
        fun s hs p b k h => by
          obtain ⟨q, hn, hq⟩ := h.one hA
          rcases st_said hq with h | ⟨u, hu, _, w, c, h⟩
          · obtain ⟨u, h1, h2⟩ := h.2 hn
            have := A.later u q p
            exact (ih u (by omega)).2.2 q hn b k h2
          · obtain ⟨y, hy⟩ := Quorum.exists h
            exact seen (u + 1) (by omega) p y _ (.inr hy) w c b rfl
      have extra : ∀ q d x c, (x, .notarize c) ∈ (A.extra t q d (nd R (reads R r) A (fun _ => ∅) (t + 1) q)).votes ∨
          (x, .finalize c) ∈ (A.extra t q d (nd R (reads R r) A (fun _ => ∅) (t + 1) q)).votes → ok c :=
        fun q d x c h => let ⟨y, h⟩ := hv t q d _ x c h; h.elim (props q y c) (seen _ le_rfl q y c)
      refine ⟨fun q d c h w c' b e => ?_, fun q d x c h => ?_, ?_⟩
      · rcases (pk_props _ _ _ _ _ _ _ _).1 h with ⟨_, h⟩ | ⟨_, h⟩
        · rw [(sx_propose.1 h).2.2] at e
          obtain ⟨rfl, h, _⟩ := carry_eq (Block.mk.inj e).2.2
          exact state t (Nat.le_succ _) q _ r h
        · rw [hp] at h; exact h.elim
      · rcases h with h | h <;> rcases (pk_votes _ _ _ _ _ _ _ _).1 h with ⟨_, h⟩ | ⟨_, h, _⟩
        · refine (sx_votes h).elim (fun h => seen _ le_rfl q x c (.inl h)) fun h => ?_
          obtain ⟨y, hy⟩ := (kept _ q).prop c h.2
          exact props q y c hy
        · exact extra q d x c (.inl h)
        · refine (sx_votes h).elim (fun h => seen _ le_rfl q x c (.inr h)) fun h => ?_
          obtain ⟨y, hy⟩ := Quorum.exists ((kept _ q).fin c h.2).2.2
          exact seen _ le_rfl q y c (.inl hy)
        · exact extra q d x c (.inr h)
      · rintro q hq b k (⟨_, h⟩ | ⟨j, _, h⟩)
        · exact ⟨t, b, below_refl b, q, hq, h⟩
        · exact state _ le_rfl q b _ h
  have copy : ∀ g t, (∀ y c, (y, c) ∈ (cp R (reads R r) A (fun _ => ∅) t g).1.props → ok c) ∧
      ∀ y c, (y, .notarize c) ∈ (cp R (reads R r) A (fun _ => ∅) t g).1.seen ∨
        (y, .finalize c) ∈ (cp R (reads R r) A (fun _ => ∅) t g).1.seen → ok c := fun g t => by
    induction t with
    | zero => exact ⟨fun _ _ h => h.elim, fun _ _ h => h.elim False.elim False.elim⟩
    | succ t ih =>
      have fake := fun y c h => let ⟨y, h⟩ := hf t g _ y c h; h.elim (ih.1 y c) (ih.2 y c)
      have arrV : ∀ u q e, e ∈ (arr R (reads R r) A (fun _ => ∅) t g u q).1.votes →
          e ∈ (pk R (reads R r) A (fun _ => ∅) u q g).1.votes := fun u q e h => by
        unfold arr at h
        split_ifs at h
        · exact h
        · exact h.elim
      rw [cp_succ]
      simp only [act, step_seen, step_props]
      refine ⟨fun y c h => h.elim (ih.1 y c) fun ⟨u, h⟩ => ?_, ?_⟩
      · unfold arr at h
        split_ifs at h
        · exact (key u).1 y g c h
        · exact h.elim
      · rintro y c ((h | ⟨u, q, h⟩ | h) | h | ⟨u, q, h⟩ | h)
        · exact ih.2 y c (.inl h)
        · exact (key u).2.1 q g y c (.inl (arrV u q _ h))
        · exact fake y c (.inl h)
        · exact ih.2 y c (.inr h)
        · exact (key u).2.1 q g y c (.inr (arrV u q _ h))
        · exact fake y c (.inr h)
  rintro g _ t b h
  obtain ⟨q, hn, hq⟩ := h.one hA
  rcases cp_said hq with h | ⟨u, _, w, c, h⟩
  · obtain ⟨u, h⟩ := h.2 hn
    exact (key u).2.2 q hn b r h
  · obtain ⟨y, hy⟩ := Quorum.exists h
    exact (copy g u).2 y _ (.inr hy) w c b rfl

/-- This signer signs final blocks alone in each form of run 2, after each past. -/
theorem reads_final (E : Past P) (R : Simplex P) (r Δ : ℕ) (hΔ : 0 < Δ) (C X K : Finset P) (g : P)
    (h : Second E R C X K g) : FinalAlone R (reads R r) (second E Δ hΔ R.T C X K g) fun _ => ∅ := by
  refine reads_final_of h.2.2.2.1.le (fun _ _ _ _ => rfl) (fun t p d n x c h => ?_) fun t p n x c h => ?_
  · rcases h with ⟨_, ⟨_, h⟩ | ⟨_, y, b, h, _, h' | h'⟩⟩ | ⟨_, ⟨_, h⟩ | ⟨_, y, b, h, _, h' | h'⟩⟩ <;>
      first | (cases h'; exact ⟨y, .inl h⟩) | cases h' | cases h
  · rcases h with ⟨_, _, y, b, _, h', h⟩ | ⟨_, _, y, b, _, h', h⟩ <;> cases h'
    exact ⟨y, .inr (.inl h)⟩

theorem not_below_parent {w : ℕ} {a : Block Pay} {x : Pay} : ¬ (Block.mk w a x).Below a := by
  let depth : Block Pay → ℕ := fun b => b.rec 0 fun _ _ _ d => d + 1
  have key : ∀ c b : Block Pay, b.Below c → depth b ≤ depth c := fun c => by
    induction c with
    | genesis => intro b h; obtain rfl : b = .genesis := h; exact le_rfl
    | mk v p y ih => rintro b (rfl | h); exacts [le_rfl, (ih b h).trans (Nat.le_succ _)]
  exact fun h => Nat.not_succ_le_self _ (key _ _ h)

/-- Control: an adversary that may write payloads takes this signer off the chain. So the demand on safety cannot be
asked under each adversary, if the adversary is chosen after the world. -/
theorem reads_void [Fintype P] (E : Past P) (R : Simplex P) (r Δ : ℕ) (tell : ℕ → P → P → Prop) (a : Block ℕ)
    (hN : Fintype.card P = 3 * R.f + 1) (hf : 1 ≤ R.f) (h2 : 2 ≤ Δ) (hT : 3 ≤ R.T)
    (hE : Enters E R (reads R r) (E.play {R.lead E.v} tell) (fun _ => ∅) a) :
    ∃ A, Settles R Δ A ∧ ¬ OnChain R (reads R r) A fun _ => ∅ := by
  have hΔ : 0 < Δ := by omega
  let A' : Adversary P ℕ := instant E Δ hΔ (R.lead E.v) tell
  let b : Block ℕ := .mk (E.v + 1) a 0
  let A : Adversary P ℕ := { A' with fake := fun _ _ _ => {e | e.2 = .finalize (.mk 0 .genesis (code b + 1))} }
  have same : ∀ t, (run R (reads R r) A (fun _ => ∅) t).st = (run R (reads R r) A' (fun _ => ∅) t).st ∧
      (run R (reads R r) A (fun _ => ∅) t).sent = (run R (reads R r) A' (fun _ => ∅) t).sent := fun t => by
    induction t with
    | zero => exact ⟨rfl, rfl⟩
    | succ t ih =>
      simp only [run, tick, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  obtain ⟨p, _, hp⟩ := exists_mem_notMem_of_card_lt_card (s := {R.lead E.v}) (t := univ)
    (by rw [card_univ, card_singleton]; omega)
  have fin : Final R (reads R r) A (fun _ => ∅) (E.t + 5) (block E R (reads R r) A' (fun _ => ∅) a) := by
    have q := seen_instant (D := reads R r) (A := A') hN hf h2 hT rfl (instant_entry (by omega) hE) p
    rw [show E.t + 6 = E.t + 5 + 1 from rfl, nd, st, ← (same _).1] at q
    exact ⟨_, below_refl _, p, hp, q⟩
  obtain ⟨H, hH⟩ := past_bound E
  refine ⟨A, ⟨hf, H, fun s q d => ?_⟩, fun h => ?_⟩
  · have := hH s
    simp only [A, A', instant]
    split_ifs with h1
    · have := this h1 q d; omega
    · omega
    · omega
  have hold : (reads R r).holds (copy R (reads R r) A (fun _ => ∅) 0 (R.lead E.v)).2 b :=
    ⟨univ, by rw [card_univ]; omega, fun q _ => .inr (.inr ⟨rfl, 0, .genesis, univ, by rw [card_univ]; omega,
      fun q _ => by rw [step_seen]; exact .inr (.inr rfl)⟩)⟩
  rcases h _ (mem_singleton_self _) 0 b hold _ _ fin with (h | h) | h | h
  · exact absurd (Block.mk.inj h).1 (Nat.succ_ne_self _)
  · exact not_below_parent h
  · exact absurd (Block.mk.inj h).1.symm (Nat.succ_ne_self _)
  · exact not_below_parent h

/-- A share of degree `f + 1` rides on each vote to finalize. A party holds the signature with its own share and those
of `f + 1` others, a signature covers the ancestors of its block, and only due blocks are signed. -/
abbrev rides (f : ℕ) (Due : Block Unit → Prop) : Design P Unit :=
  collect (fun _ _ => ()) (fun n _ => {b | .finalize b ∈ n.cast}) (fun _ => ∅)
    fun s b => Due b ∧ ∃ c, b.Below c ∧ ∃ Q : Finset P, f + 1 ≤ #Q ∧ ∀ q ∈ Q, (q, c) ∈ s

/-- This signer always lags less than one delay on due blocks. -/
theorem rides_quick [Fintype P] (R : Simplex P) (Due : Block Unit → Prop) (Δ : ℕ) (hN : Fintype.card P = 3 * R.f + 1)
    (hf : 1 ≤ R.f) (hΔ : 0 < Δ) : Quick R (rides R.f Due) Due Δ fun _ => ∅ := by
  rintro A hA hn u b hb ⟨c, h1, p, _, Q, cQ, hQ⟩
  obtain ⟨Q', h2, h3⟩ := exists_subset_card_eq (s := Q \ A.bad) (n := R.f + 1)
    (by have := le_card_sdiff A.bad Q; omega)
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card (s := Q' ∪ A.bad) (t := univ) (by
    have := card_union_le Q' A.bad; rw [card_univ]; omega)
  rw [notMem_union] at hg
  refine ⟨g, hg.2, u, by omega, hb, c, h1, Q', h3.ge, fun q hq => ?_⟩
  obtain ⟨h4, h5⟩ := mem_sdiff.1 (h2 hq)
  obtain ⟨v, x, h6, h7⟩ := seen_cast (t := u + 1) (hQ q h4) h5
  exact said_st (u := v) hg.2 h5 (fun e => hg.1 (e ▸ hq)) (by rw [hn] at h6 ⊢; omega) h7

/-- Control: at `f = 1` this signer stays on the chain under each adversary, and always lags less than one delay. -/
theorem rides_escapes [Fintype P] (R : Simplex P) (Due : Block Unit → Prop) (Δ : ℕ) (hN : Fintype.card P = 4)
    (hf : R.f = 1) (hΔ : 0 < Δ) :
    (∀ A : Adversary P Unit, #A.bad ≤ R.f → OnChain R (rides R.f Due) A fun _ => ∅) ∧
      Quick R (rides R.f Due) Due Δ fun _ => ∅ := by
  have hN' : Fintype.card P = 3 * R.f + 1 := by omega
  refine ⟨?_, rides_quick R Due Δ hN' hf.ge hΔ⟩
  rintro A hA g hg t b ⟨_, c, h1, Q', cQ', hQ'⟩ u b' ⟨c', h5, p, _, h6⟩
  have good : ∀ q ≠ g, q ∉ A.bad := fun q hq h => hq (card_le_one.1 (hf ▸ hA) q h g hg)
  have cast : ∀ q ∈ Q', q ∉ A.bad ∧ Casts R (rides R.f Due) A (fun _ => ∅) q (.finalize c) := fun q hq =>
    have h := (cp_said (t := t + 1) (hQ' q hq)).resolve_right fun ⟨_, h⟩ => h
    ⟨good q h.1, let ⟨v, h⟩ := h.2 (good q h.1); ⟨v + 1, h⟩⟩
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < #Q' by omega)
  refine locked_total hN' hA ⟨(cast a ha).2.fin.1, ?_⟩ (locked_of_final hN' hA (backed (t := u + 1) h6)) h1 h5
  rintro ⟨Q, cQ, hQ⟩
  have : #Q ≤ #Q'ᶜ := card_le_card fun q hq => mem_compl.2 fun h => (cast q h).2.fin.2 (hQ q hq (cast q h).1)
  rw [card_compl] at this
  omega

theorem points_first [Fintype P] {pay takes} (E : Past P) (R : Simplex P) (Δ : ℕ) (hΔ : 0 < Δ) (C X : Finset P)
    (a : Block Pay) (h : Setting E R Δ C X) (hl : R.lead (E.v + 1) ∉ X)
    (hE : Enters E R (collect pay (points R) takes fun s b => Enough R.f s b 1) E.calm (fun _ => ∅) a) :
    let D : Design P Pay := collect pay (points R) takes fun s b => Enough R.f s b 1
    ∃ g ∉ C, D.holds (state R D (first E Δ hΔ C X) (fun _ => ∅) (E.t + 4 * Δ) g).2
      (block E R D E.calm (fun _ => ∅) a) := by
  obtain ⟨hN, hf, hT, hC, hX, hd, h1⟩ := h
  obtain ⟨g, _, hg⟩ := exists_mem_notMem_of_card_lt_card (s := C ∪ X) (t := univ)
    (by rw [card_univ, card_union_of_disjoint hd]; omega)
  rw [notMem_union] at hg
  refine ⟨g, hg.1, X, hX.ge, fun q hq => said_st (u := E.t + 3 * Δ) hg.1 (disjoint_right.1 hd hq)
    (fun e => hg.2 (e ▸ hq)) (by simp only [first]; split_ifs <;> omega) (.inl ⟨rfl, ?_⟩)⟩
  exact seen₁ ⟨hN, hT, by omega, hC, hX, hd, h1, hl, hE⟩ le_rfl hq

/-- In run 1 the toy signer with one opening has the signature one delay after finality, in each view. -/
theorem waits_first [Fintype P] (E : Past P) (R : Simplex P) (Δ : ℕ) (hΔ : 0 < Δ) (C X : Finset P) (a : Block Unit)
    (h : Setting E R Δ C X) (hl : R.lead (E.v + 1) ∉ X) (hE : Enters E R (waits R 1) E.calm (fun _ => ∅) a) :
    ∃ g ∉ C, (waits R 1).holds (state R (waits R 1) (first E Δ hΔ C X) (fun _ => ∅) (E.t + 4 * Δ) g).2
      (block E R (waits R 1) E.calm (fun _ => ∅) a) :=
  points_first E R Δ hΔ C X a h hl hE

/-- So has the toy signer that reads payloads. -/
theorem reads_first [Fintype P] (E : Past P) (R : Simplex P) (Δ : ℕ) (hΔ : 0 < Δ) (C X : Finset P) (a : Block ℕ)
    (h : Setting E R Δ C X) (hl : R.lead (E.v + 1) ∉ X) (hE : Enters E R (reads R 1) E.calm (fun _ => ∅) a) :
    ∃ g ∉ C, (reads R 1).holds (state R (reads R 1) (first E Δ hΔ C X) (fun _ => ∅) (E.t + 4 * Δ) g).2
      (block E R (reads R 1) E.calm (fun _ => ∅) a) :=
  points_first E R Δ hΔ C X a h hl hE

/-- At `f ≥ 2` let the signer whose shares ride on votes sign the blocks of the views in `S` alone. It never holds the
signature on another block, it has no lag on these, and it leaves the chain in a written run 2 at each view of `S`. -/
theorem rides_caught [Fintype P] (R : Simplex P) (S : Set ℕ) (Δ : ℕ) (hΔ : 0 < Δ) (hN : Fintype.card P = 3 * R.f + 1)
    (hf : 2 ≤ R.f) (hT : 3 * Δ ≤ R.T) :
    let D : Design P Unit := rides R.f fun b => b.view ∈ S
    (∀ s b, b.view ∉ S → ¬ D.holds s b) ∧ Quick R D (fun b => b.view ∈ S) Δ (fun _ => ∅) ∧
      ∀ k, k + 1 ∈ S → ∃ C X K g, Setting (Lag.steady P Δ hΔ k) R Δ C X ∧ Second (Lag.steady P Δ hΔ k) R C X K g ∧
        ¬ OnChain R D (second (Lag.steady P Δ hΔ k) Δ hΔ R.T C X K g) fun _ => ∅ := by
  intro D
  have quick := rides_quick R (fun b => b.view ∈ S) Δ hN (by omega) hΔ
  refine ⟨fun s b hb h => hb h.1, quick, fun k hk => ?_⟩
  obtain ⟨a, _, hE⟩ := Proof.steady P Unit R D Δ hΔ k ∅ (fun _ _ _ => True) (fun _ => ∅) hN hT
  by_contra h
  push Not at h
  exact notQuick P Unit R D Δ hΔ (fun _ => ∅) (fun b => b.view ∈ S) k a hN hf hT hE hk h quick

/-- The setting of the two runs in view 5, at 25 parties with 8 corrupt, for each signer and each choice of `g`. -/
theorem at_25 (D : Design (Fin 25) Pay) (ω : Fin 25 → D.S) :
    let R : Simplex (Fin 25) := ⟨8, 30, fun v => .ofNat 25 v⟩
    let E := Lag.steady (Fin 25) 10 (Nat.succ_pos 9) 4
    (∃ a, Enters E R D E.calm ω a) ∧
      ∃ C X, Setting E R 10 C X ∧ R.lead (E.v + 1) ∈ C ∧ ∀ g ∉ C, ∃ K, Second E R C X K g := by
  intro R E
  have hN : Fintype.card (Fin 25) = 3 * R.f + 1 := Fintype.card_fin 25
  have hT : 3 * 10 ≤ R.T := le_rfl
  have h5 : R.lead E.v = 5 := rfl
  have h6 : R.lead (E.v + 1) = 6 := rfl
  have hX : #({9, 10, 11, 12, 13, 14, 15, 16, 17} : Finset (Fin 25)) = R.f + 1 := by change _ = 9; decide
  have hC : #({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 25)) = R.f := by change _ = 8; decide
  have hd : Disjoint ({1, 2, 3, 4, 5, 6, 7, 8} : Finset (Fin 25)) {9, 10, 11, 12, 13, 14, 15, 16, 17} := by decide
  obtain ⟨a, _, h⟩ := Proof.steady _ Pay R D 10 (Nat.succ_pos 9) 4 ∅ (fun _ _ _ => True) ω hN hT
  exact ⟨⟨a, h⟩, _, _, ⟨hN, by change 2 ≤ 8; omega, hT, hC, hX, hd, by rw [h5]; decide⟩, by rw [h6]; decide,
    fun _ hg => exists_second (by change 1 ≤ 8; omega) hX hd (by rw [h6]; decide) hg⟩

end LowerBounds.Signer.Lag.Witness
