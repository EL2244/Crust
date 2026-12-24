import MoulinHelped.Witness.Runs.KeyValLate
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type}

def Kinds : List (Finset (Party G) × Bool) → PostCommit G β → Prop
  | ks, .done _ => ks = []
  | _, .fail => True
  | ks, .send m k => ∃ e s ks', ks = (e, s) :: ks' ∧ m.echo = e ∧ m.spread = s ∧ ∀ r l, Kinds ks' (k r l)
  | ks, .ask _ k => ∀ y, Kinds ks (k y)

theorem Kinds.bind : ∀ {ks ks' : List (Finset (Party G) × Bool)} {p : PostCommit G α} {f : α → PostCommit G β},
    Kinds ks p → (∀ a, Kinds ks' (f a)) → Kinds (ks ++ ks') (p >>= f)
  | ks, ks', .done a, f, hp, hf => by
    have : ks = [] := hp
    subst this; exact hf a
  | _, _, .fail, _, _, _ => trivial
  | ks, ks', .send m k, f, hp, hf => by
    obtain ⟨e, s, ks₀, rfl, he, hs, hk⟩ := hp
    exact ⟨e, s, ks₀ ++ ks', rfl, he, hs, fun r l => Kinds.bind (hk r l) hf⟩
  | ks, ks', .ask x k, f, hp, hf => fun y => Kinds.bind (hp y) hf

theorem Kinds.pure (a : β) : Kinds [] (Pure.pure a : PostCommit G β) := rfl
theorem Kinds.flight (m : Outgoing G OutputShares) : Kinds [(m.echo, m.spread)] (exchange m : PostCommit G _) :=
  ⟨_, _, [], rfl, rfl, rfl, fun _ _ => rfl⟩
theorem Kinds.flight' {m : Outgoing G OutputShares} {e : Finset (Party G)} {s : Bool} (he : m.echo = e) (hs : m.spread = s) :
    Kinds [(e, s)] (exchange m : PostCommit G _) := he ▸ hs ▸ Kinds.flight m
theorem Kinds.require (p : Prop) : Kinds [] (MoulinHelped.require p : PostCommit G Unit) := by
  unfold MoulinHelped.require; split
  · rfl
  · trivial
theorem Kinds.fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : Kinds [] (MoulinHelped.fitted s f l : PostCommit G _) := by
  unfold MoulinHelped.fitted; cases fit G.point s f l
  · trivial
  · rfl
theorem Kinds.ask (x : Ask) : Kinds [] (MoulinHelped.ask x : PostCommit G x.Ans) := fun _ => rfl
theorem Kinds.map (f : α → β) {ks : List (Finset (Party G) × Bool)} {p : PostCommit G α} (hp : Kinds ks p) : Kinds ks (f <$> p) := by
  have := Kinds.bind (ks' := []) hp fun a => Kinds.pure (f a)
  rw [List.append_nil] at this; exact this

theorem Kinds.bind_eq {ks ks' K : List (Finset (Party G) × Bool)} {p : PostCommit G α} {f : α → PostCommit G β}
    (hp : Kinds ks p) (hf : ∀ a, Kinds ks' (f a)) (h : ks ++ ks' = K) : Kinds K (p >>= f) := h ▸ Kinds.bind hp hf

variable (t : Task G) (i : Party G)

theorem kinds_listing (s e : Finset (Party G)) (x : OutputShares → Vals) (st : Step) :
    Kinds [(e, false)] (listing i s e x st : PostCommit G _) := Kinds.map _ (Kinds.flight' rfl rfl)

theorem kinds_opened (x : OutputShares → Vals) (st : Step) : Kinds [(t.parties, false)] (openChecked t i x st) := by
  unfold openChecked
  exact Kinds.bind_eq (kinds_listing i _ _ _ _) (fun _ => Kinds.bind_eq (Kinds.fitted _ _ _) (fun _ => Kinds.pure _) rfl) rfl

theorem kinds_spread (n : ℕ × ℕ) (x more : OutputShares → Vals) (st : Step) :
    Kinds [(t.parties, true), (t.parties, false)] (openBatched t i n x more st) := by
  unfold openBatched
  refine Kinds.bind_eq (Kinds.flight' rfl rfl) (ks' := [(t.parties, false)]) (fun y => ?_) rfl
  obtain ⟨_, l⟩ := y
  refine Kinds.bind_eq (Kinds.fitted _ _ _) (ks' := [(t.parties, false)]) (fun own => ?_) rfl
  refine Kinds.bind_eq (kinds_listing i _ _ _ _) (ks' := []) (fun l' => ?_) rfl
  exact Kinds.bind_eq (Kinds.fitted _ _ _) (fun _ => Kinds.pure _) rfl

theorem kinds_storing (key : KeyInfo) (share : OutputShares → Vals) : Kinds [(t.parties, false)] (storing t.parties key share : PostCommit G Unit) := by
  unfold storing
  exact Kinds.bind_eq (Kinds.ask _) (fun _ => Kinds.bind_eq (Kinds.flight' rfl rfl) (fun _ => Kinds.ask _) rfl) rfl

theorem kinds_tagTest (of n : ℕ) (x : OutputShares → Vals) (s : Vals) (more : Check.Kp × Kq → OutputShares → Vals) :
    Kinds [(t.testers, false), (t.testers, false), (t.testers, false), (t.testers, false)] (tagTest t i of n x s more) := by
  have hl : ∀ (k : ℕ) (y : OutputShares → Vals), Kinds [(t.testers, false)] (tagList t i k of x s y) := fun k y =>
    Kinds.bind_eq (kinds_listing i _ _ _ _) (fun _ => Kinds.bind_eq (Kinds.fitted _ _ _) (fun _ => Kinds.pure _) rfl) rfl
  rw [tested_eq]
  refine Kinds.bind_eq (hl _ _) (ks' := [_, _, _]) (fun _ => ?_) rfl
  refine Kinds.bind_eq (hl _ _) (ks' := [_, _]) (fun _ => ?_) rfl
  refine Kinds.bind_eq (hl _ _) (ks' := [_]) (fun _ => ?_) rfl
  exact Kinds.bind_eq (hl _ _) (ks' := []) (fun _ => Kinds.require _) rfl

def keyKinds : List (Finset (Party G) × Bool) := [(∅, false), (t.parties, false), (t.parties, true), (t.parties, false), (t.testers, false),
  (t.testers, false), (t.testers, false), (t.testers, false), (t.parties, false)]

theorem kinds_keying (rid : Dig) (no of : ℕ) : Kinds (keyKinds t) (keygenFinish t i rid no of) := by
  unfold keygenFinish
  refine Kinds.bind_eq (Kinds.flight' rfl rfl) (ks' := (keyKinds t).drop 1) (fun y => ?_) rfl
  obtain ⟨r, _⟩ := y
  refine Kinds.bind_eq (kinds_opened t i _ _) (ks' := (keyKinds t).drop 2) (fun ω => ?_) rfl
  refine Kinds.bind_eq (Kinds.ask _) (ks' := (keyKinds t).drop 2) (fun _ => ?_) rfl
  refine Kinds.bind_eq (Kinds.ask _) (ks' := (keyKinds t).drop 2) (fun _ => ?_) rfl
  refine Kinds.bind_eq (kinds_spread t i _ _ _ _) (ks' := (keyKinds t).drop 4) (fun z => ?_) rfl
  obtain ⟨Tz, y⟩ := z
  refine Kinds.bind_eq (Kinds.require _) (ks' := _) (fun _ => ?_) rfl
  refine Kinds.bind_eq (Kinds.require _) (ks' := _) (fun _ => ?_) rfl
  exact Kinds.bind_eq (kinds_tagTest t i _ _ _ _ _) (ks' := [(t.parties, false)]) (fun _ => kinds_storing t _ _) rfl

theorem kinds_keyQ (D₀ : Transcript G) (j : Party G) : Kinds (keyKinds t) (keyQ t D₀ j) := Kinds.map _ (kinds_keying t j _ _ _)

variable (g : Oracles)

theorem kinds_servedLog {ks : List (Finset (Party G) × Bool)} (p : PostCommit G β) (h : Kinds ks p) : Kinds ks (servedLog g p).2 := by
  induction p with
  | done _ => exact h
  | fail => exact h
  | send m k _ => exact h
  | ask x k ih =>
    cases x with
    | matrix rho => exact ih _ (h _)
    | weights rid ω => exact ih _ (h _)
    | store key sh => exact ih _ (h _)
    | report key => exact ih _ (h _)
    | spend key A m => exact h
    | offsets r A mu wt => exact h

theorem kinds_lq_of (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) (hnew : t.receivers = ∅) :
    ∀ n j, Kinds ((keyKinds t).drop n) (lq g t S own (keyQ t D₀) n j)
  | 0, j => kinds_servedLog g _ (kinds_keyQ t D₀ j)
  | n + 1, j => by
    have ih : Kinds ((keyKinds t).drop n) (lateAt g t S own (keyQ t D₀) n j).2 := kinds_lq_of S own D₀ hnew n j
    have hna : ∀ x k, (lateAt g t S own (keyQ t D₀) n j).2 ≠ .ask x k := (lateAt_every t g S own D₀ n j hnew).2
    show Kinds _ (lateAt g t S own (keyQ t D₀) (n + 1) j).2
    simp only [lateAt]
    generalize hq : (lateAt g t S own (keyQ t D₀) n j).2 = q at ih hna
    cases q with
    | send m k =>
      obtain ⟨e, s, ks', hks, -, -, hk⟩ := ih
      have : (keyKinds t).drop (n + 1) = ks' := by rw [← List.drop_drop, hks]; rfl
      rw [this]; exact kinds_servedLog g _ (hk _ _)
    | done b =>
      have h0 : (keyKinds t).drop n = [] := ih
      show (keyKinds t).drop (n + 1) = []
      rw [← List.drop_drop, h0]; rfl
    | fail => trivial
    | ask x k => exact absurd rfl (hna x k)

theorem kinds_lq (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) (n : ℕ) (j : Party G)
    (hnew : t.receivers = ∅ := by first | rfl | assumption) : Kinds ((keyKinds t).drop n) (lq g t S own (keyQ t D₀) n j) :=
  kinds_lq_of t g S own D₀ hnew n j

theorem align_key (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G) (n : ℕ) (i j : Party G)
    {fi fj : Outgoing G OutputShares} {ki kj : Broadcast G → (Party G → Vals) → PostCommit G (Option ReadyBatch)}
    (hi : lq g t S own (keyQ t D₀) n i = .send fi ki) (hj : lq g t S own (keyQ t D₀) n j = .send fj kj)
    (hnew : t.receivers = ∅ := by first | rfl | assumption) : fi.echo = fj.echo ∧ fi.spread = fj.spread := by
  have h1 := kinds_lq t g S own D₀ n i hnew
  have h2 := kinds_lq t g S own D₀ n j hnew
  rw [hi] at h1; rw [hj] at h2
  obtain ⟨e, s, ks, hks, he, hs, -⟩ := h1
  obtain ⟨e', s', ks', hks', he', hs', -⟩ := h2
  rw [hks] at hks'
  obtain ⟨⟨rfl, rfl⟩, -⟩ := List.cons.inj hks'
  exact ⟨he.trans he'.symm, hs.trans hs'.symm⟩
end MoulinHelped.Witness
