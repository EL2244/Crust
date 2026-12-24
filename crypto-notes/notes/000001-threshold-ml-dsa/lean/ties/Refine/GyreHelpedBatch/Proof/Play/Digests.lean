import Refine.GyreHelpedBatch.Statement.Play.Digests
import Refine.GyreHelpedBatch.Proof.Play.DigestsWalk
import Refine.GyreHelpedBatch.Proof.Play.BatchShape
/-! # Digests cover the names -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} (O : Oracles) (key : Keys c)

variable {O key} {γ : CoinIn c.p → Ext Fq} {α β : Type}
theorem can_bind {p : Moves c α} {f : α → Moves c β} {b} (h : Can γ (p >>= f) b) : ∃ a, Can γ p a ∧ Can γ (f a) b := by
  induction p with
  | ret a => exact ⟨a, rfl, h⟩
  | draw l k ih => exact let ⟨v, h⟩ := h; let ⟨a, h1, h2⟩ := ih v h; ⟨a, ⟨v, h1⟩, h2⟩
  | ask x k ih => exact let ⟨v, e, h⟩ := h; let ⟨a, h1, h2⟩ := ih v h; ⟨a, ⟨v, e, h1⟩, h2⟩
theorem can_map {p : Moves c α} {f : α → β} {b} (h : Can γ (f <$> p) b) : ∃ a, Can γ p a ∧ f a = b := can_bind (f := fun a => pure (f a)) h
theorem can_move {mv : Move c.p lock} {f : mv.Reply → Moves c β} {b} (h : Can γ (move mv >>= f) b) : ∃ v, Can γ (f v) b :=
  let ⟨v, _, h⟩ := can_bind h; ⟨v, h⟩
theorem Can.leaves {p : Moves c α} {a} {P : α → Prop} (u : Can γ p a) (h : Leaves P p) : P a := by
  induction p with
  | ret b => exact u ▸ h
  | draw l k ih => exact let ⟨v, u⟩ := u; ih v u (h v)
  | ask x k ih => exact let ⟨v, _, u⟩ := u; ih v u (h v)

/-- The digest after the broadcasts `bs`, from the name that hashes `x`, on listed inputs. -/
inductive Links' (O : Oracles) (l : List Inp) (x : List Bytes) : List Bytes → Bytes → Prop
  | start : (label "batch", x) ∈ l → Links' O l x [] (ofFn (O.digest (label "batch") x))
  | next {bs d b} : Links' O l x bs d → (label "common", [d, b]) ∈ l → Links' O l x (bs ++ [b]) (nextDg O d b)
theorem Links'.mono {l l' x bs d} (h : Links' O l x bs d) (s : l ⊆ l') : Links' O l' x bs d := by
  induction h with
  | start h => exact .start (s h)
  | next _ h ih => exact .next ih (s h)
theorem Links'.first {l x bs d} (h : Links' O l x bs d) : (label "batch", x) ∈ l := by
  induction h with
  | start h => exact h
  | next _ _ ih => exact ih
theorem Links'.unique {l x x' bs bs' d d'} (hH : ∀ x ∈ l, ∀ y ∈ l, O.digest x.1 x.2 = O.digest y.1 y.2 → x = y) (h : Links' O l x bs d)
    (h' : Links' O l x' bs' d') (e : d = d') : x = x' ∧ bs = bs' := by
  have ne : label "batch" ≠ label "common" := by decide
  induction h generalizing bs' d' with
  | start hx => cases h' with
    | start hy => exact ⟨(Prod.mk.inj (hH _ hx _ hy (List.ofFn_injective e))).2, rfl⟩
    | next _ hy => exact absurd (Prod.mk.inj (hH _ hx _ hy (List.ofFn_injective e))).1 ne
  | next _ hx ih => cases h' with
    | start hy => exact absurd (Prod.mk.inj (hH _ hy _ hx (List.ofFn_injective e.symm))).1 ne
    | next c hy =>
      have := (Prod.mk.inj (hH _ hx _ hy (List.ofFn_injective e))).2
      simp only [List.cons.injEq, and_true] at this
      exact ⟨(ih c this.1).1, by rw [(ih c this.1).2, this.2]⟩

/-- The coins of a batch. -/
def coinsOf (γ : CoinIn c.p → Ext Fq) (rid : Rid c.p) (V : List (Input c.k)) (t : Tag) : Ext Fq := γ (.inl (rid, Input.hashed V), t)
/-- A running entry: its name hashes its run, task and nonces, and its view and digest come from one list of broadcasts. -/
def Traced (O : Oracles) (γ : CoinIn c.p → Ext Fq) (l : List Inp) (e : Entry c) : Prop := ∃ b bs,
  (e.t = c.size e.given.2 ∧ e.ns = fun a : Fin c.M => listed e.given.2 ((b.drop (64 * a)).take 64)) ∧
  e.y.rid = ofFn (O.digest (label "batch") [ofFn (dig e.r), ofFn e.given.2, b]) ∧
  Links' O l [ofFn (dig e.r), ofFn e.given.2, b] bs e.y.dg ∧ Leads (g := c.g) (skel c e.t) (coinsOf γ e.rid) bs e.y.view
variable {l l' : List Inp} {e e' : Entry c} {n : ℕ} {k : Book c} {b : Bytes}
theorem Traced.mono (h : Traced O γ l e) (s : l ⊆ l') : Traced O γ l' e :=
  let ⟨b, bs, h1, h2, h3, h4⟩ := h; ⟨b, bs, h1, h2, h3.mono s, h4⟩
theorem Traced.silent (h : Traced O γ l e) {y : Helper c.g} {own} {i} (e1 : y.rid = e.y.rid) (e2 : y.dg = e.y.dg)
    (e3 : y.view = e.y.view ++ [i]) (p : ∀ r, pace (g := c.g) (skel c e.t) (coinsOf γ e.rid) (e.y.view, r) = (e.y.view ++ [i], r)) :
    Traced O γ l { e with y := y, own := own } :=
  let ⟨b, bs, h1, h2, h3, h4⟩ := h; ⟨b, bs, h1, e1.trans h2, e2 ▸ h3, e3 ▸ h4.silent p⟩
theorem Traced.loud (h : Traced O γ l e) {y : Helper c.g} {i} (e1 : y.rid = e.y.rid) (e2 : y.dg = nextDg O e.y.dg b)
    (e3 : y.view = e.y.view ++ [i]) (m : (label "common", [e.y.dg, b]) ∈ l)
    (p : ∀ r, pace (g := c.g) (skel c e.t) (coinsOf γ e.rid) (e.y.view, [b] ++ r) = (e.y.view ++ [i], r)) : Traced O γ l { e with y := y } :=
  let ⟨b₀, bs, h1, h2, h3, h4⟩ := h; ⟨b₀, bs ++ [b], h1, e1.trans h2, e2 ▸ .next h3 m, e3 ▸ h4.snoc p⟩
theorem traced_taken {v f} (h : Traced O γ l e) (hn : (skel c e.t).run e.y.view = .take f) (u : Can γ (e.taken O key n v) e') :
    Traced O γ l e' ∧ e'.y.stage = e.y.stage := by
  obtain ⟨_, u⟩ := can_move u
  cases u
  exact ⟨h.silent (own := e.own) rfl rfl rfl (pace_take hn), rfl⟩
theorem traced_hear (h : Traced O γ l e) (m : (label "common", [e.y.dg, b]) ∈ l) (u : Can γ (hear O key n e k b) (.ok e')) :
    Traced O γ l e' ∧ e'.y.stage = e.y.stage := by
  have sk := (blank_skel (O := O) (key := key) e).symm
  unfold hear at u
  dsimp only at u
  split at u <;> rename_i hn <;> (try rw [hn] at sk)
  · split at u
    · obtain ⟨a, u, e⟩ := can_map u; cases e; exact traced_taken h sk u
    · cases u
  · split at u
    · split_ifs at u
      · obtain ⟨_, u⟩ := can_move u
        obtain ⟨a, u, e₁⟩ := can_map u; cases e₁
        exact traced_taken (e := { e with y := e.y.after [.echoed] }) (h.silent (own := e.own) rfl rfl rfl (pace_echo sk))
          (by show Plan.run _ (e.y.view ++ [.echoed]) = _; rw [run_snoc (g := c.g), sk]; rfl) u
      · cases u
    · cases u
  · split at u
    · split_ifs at u
      · obtain ⟨_, u⟩ := can_move u
        obtain ⟨a, u, e₁⟩ := can_map u; cases e₁; cases u
        exact ⟨h.silent (own := e.own) rfl rfl rfl (pace_echo sk), rfl⟩
      · cases u
    · cases u
  · split at u
    · rename_i ho
      obtain ⟨_, u⟩ := can_move u; cases u
      exact ⟨h.loud rfl rfl rfl m (pace_shown sk (by simpa using ho)), rfl⟩
    · cases u
  · split at u
    · rename_i ho
      split_ifs at u
      · cases u
      · obtain ⟨_, u⟩ := can_move u; cases u
        exact ⟨h.loud rfl rfl rfl m (by have := pace_listed (cf := coinsOf γ e.rid) (g := c.g) sk (by simpa using ho); rwa [List.length_map] at this), rfl⟩
      · cases u
    · cases u
  · cases u
theorem traced_toss {x} (h : Traced O γ l e) (u : Can γ (toss O key n e) x) : Traced O γ l x.1 := by
  have sk := (blank_skel (O := O) (key := key) e).symm
  unfold toss at u
  split at u
  · rename_i hn
    rw [hn] at sk
    obtain ⟨_, u⟩ := can_move u
    obtain ⟨r, ⟨v, hv, rfl⟩, u⟩ := can_bind u
    cases u
    obtain rfl := eq_of_heq (hv _ rfl)
    exact h.silent (own := e.own) rfl rfl rfl (pace_coin sk)
  · cases u; exact h
theorem traced_speak {x} (h : Traced O γ l e) (u : Can γ (speak O key n e) (.ok x)) : Traced O γ l x.2.1 := by
  have sk := (blank_skel (O := O) (key := key) e).symm
  unfold speak at u
  dsimp only at u
  split at u <;> rename_i hn <;> (try rw [hn] at sk)
  · split_ifs at u
    · cases u
    obtain ⟨_, u⟩ := can_move u
    split at u
    · obtain ⟨_, u⟩ := can_move u; cases u; exact h.silent (own := e.own) rfl rfl rfl (pace_deal sk)
    · cases u; exact h.silent (own := e.own) rfl rfl rfl (pace_deal sk)
  · obtain ⟨_, u⟩ := can_move u; cases u; exact h
  · obtain ⟨_, u⟩ := can_move u; cases u; exact h
  · obtain ⟨_, u⟩ := can_move u; cases u; exact h
  · cases u; exact h
  · cases u
/-- What holds of each entry of a book. -/
def Noted (O : Oracles) (γ : CoinIn c.p → Ext Fq) (l : List Inp) (e : Entry c) : Prop :=
  (e.y.stage = .start ∨ e.y.stage = .nonces → e.y.view = [] ∧ e.t = c.size e.given.2) ∧
    (e.y.stage = .running ∨ e.y.stage = .passed → Traced O γ l e)
theorem noted_set {P : Entry c → Prop} {f : ℕ → Option (Entry c)} (h : ∀ m, ∀ z ∈ f m, P z) (he : P e) : ∀ m, ∀ z ∈ update f n (some e) m, P z := by
  intro m z hz
  by_cases c : m = n
  · subst c; rw [update_self] at hz; cases hz; exact he
  · rw [update_of_ne c] at hz; exact h m z hz
theorem speak_stage {x} (u : Can γ (speak O key n e) (.ok x)) : x.2.1.y.stage = e.y.stage ∨ x.2.1.y.stage = .passed := by
  unfold speak at u
  dsimp only at u
  split at u
  · split_ifs at u
    · cases u
    obtain ⟨_, u⟩ := can_move u
    split at u
    · obtain ⟨_, u⟩ := can_move u; cases u; exact .inl rfl
    · cases u; exact .inl rfl
  · obtain ⟨_, u⟩ := can_move u; cases u; exact .inl rfl
  · obtain ⟨_, u⟩ := can_move u; cases u; exact .inl rfl
  · obtain ⟨_, u⟩ := can_move u; cases u; exact .inl rfl
  · cases u; exact .inr rfl
  · cases u
theorem toss_stage {x} (u : Can γ (toss O key n e) x) : x.1.y.stage = e.y.stage := by
  unfold toss at u
  split at u
  · obtain ⟨_, u⟩ := can_move u; obtain ⟨_, u⟩ := can_move u; cases u; rfl
  · cases u; rfl
theorem noted_round {x} (all : ∀ m, ∀ z ∈ k.procs m, Noted O γ l z) (he : Noted O γ l e) (s : e.hashes b ⊆ l)
    (u : Can γ (round O key n e k b) x) : ∀ m, ∀ z ∈ x.2.2.procs m, Noted O γ l z := by
  have stop : Noted O γ l { e with y := { e.y with stage := .failed } } := ⟨fun h => by simp at h, fun h => by simp at h⟩
  have send {e' : Entry c} {f : _ → Moves c (Except Abort Bytes × Hint c × Book c)} (t : Traced O γ l e') (st : e'.y.stage = .running)
      (u : Can γ (speak O key n e' >>= f) x) (ok : ∀ y, Can γ (f (.ok y)) x → x.2.2.procs = update k.procs n (some y.2.1))
      (no : ∀ a, Can γ (f (.error a)) x → x.2.2.procs = update k.procs n (some { e with y := { e.y with stage := .failed } })) :
      ∀ m, ∀ z ∈ x.2.2.procs m, Noted O γ l z := by
    obtain ⟨a | y, u1, u2⟩ := can_bind u
    · rw [no a u2]; exact noted_set all stop
    · rw [ok y u2]
      exact noted_set all ⟨fun h => by rcases speak_stage u1 with q | q <;> simp_all, fun _ => traced_speak t u1⟩
  unfold round at u
  dsimp only at u
  split at u <;> rename_i hs
  · cases u
    split_ifs
    · exact noted_set all ⟨fun _ => he.1 (.inl hs), fun h => by simp at h⟩
    · exact noted_set all stop
  · split_ifs at u
    · cases u; exact noted_set all stop
    · cases u; exact noted_set all stop
    obtain ⟨_, u⟩ := can_move u
    refine send (e' := { e with
        ns := fun a => listed e.given.2 ((b.drop (64 * a)).take 64)
        y := { e.y with
          stage := .running
          rid := ofFn (O.digest (label "batch") [ofFn (dig e.r), ofFn e.given.2, b])
          dg := ofFn (O.digest (label "batch") [ofFn (dig e.r), ofFn e.given.2, b]) } }) ⟨b, [], ⟨?_, rfl⟩, rfl, .start (s (by simp [Entry.hashes])), ?_⟩ rfl u (fun _ u => by cases u; rfl) fun _ u => by cases u; rfl
    · exact (he.1 (.inr hs)).2
    show Leads _ _ [] e.y.view
    rw [(he.1 (.inr hs)).1]; exact .nil
  · obtain ⟨a | e₁, u1, u2⟩ := can_bind u
    · cases u2; exact noted_set all stop
    obtain ⟨t, st⟩ := traced_hear (he.2 (.inl hs)) (s (by simp [Entry.hashes])) u1
    obtain ⟨y, u2, u3⟩ := can_bind u2
    exact send (traced_toss t u2) ((toss_stage u2).trans (st.trans hs)) u3 (fun _ u => by cases u; rfl) fun _ u => by cases u; rfl
  · cases u; exact all
  · cases u; exact all
theorem party_leaves {δ : Type} {x : Option δ} {fits} {f : δ → Moves c (Except Abort Bytes × Hint c × Book c)} {P : Book c → Prop} (h0 : P k)
    (h : ∀ z ∈ x, Leaves (fun y => P y.2.2) (f z)) : Leaves (fun y => P y.2.2) (toParty k x fits f) := by
  unfold toParty
  split
  · split_ifs
    exacts [h _ rfl, h0]
  · exact h0
theorem Kept.noted (h : Kept O key γ k l) : ∀ m, ∀ z ∈ k.procs m, Noted O γ l z := by
  induction h with
  | empty => exact fun _ _ h => by cases h
  | @step k l a v h k' _ u ih =>
    have wide {l'} (m) (z) (hz : z ∈ k.procs m) : Noted O γ (l ++ l') z :=
      ⟨(ih m z hz).1, fun s => ((ih m z hz).2 s).mono (List.subset_append_left _ _)⟩
    have same (e : Leaves (fun y => y.2.2.procs = k.procs) (shim O key a k)) {l'} : ∀ m, ∀ z ∈ k'.procs m, Noted O γ (l ++ l') z := by
      rw [show k'.procs = k.procs from u.leaves e]; exact wide
    cases a with
    | model mv =>
      obtain ⟨mv, free⟩ := mv
      refine same ?_
      cases mv <;> first | exact fun _ => rfl | exact free.elim | (intro v; show (ite _ _ _ : Book c).procs = _; split_ifs <;> rfl)
    | start j r t =>
      obtain ⟨_ | m, u⟩ := can_move u
      · cases u; exact wide
      · dsimp only at u
        split_ifs at u <;> cases u
        · exact noted_set wide ⟨fun _ => ⟨rfl, rfl⟩, fun h => by rcases h with h | h <;> cases h⟩
        · exact wide
    | round n b =>
      simp only [shim, toParty] at u
      split at u
      · rename_i e he
        split_ifs at u
        · exact noted_round wide (wide n e he) (by rw [Book.hashes, he]; exact List.subset_append_right _ _) u
        · cases u; exact wide
      · cases u; exact wide
    | handOff n b =>
      refine u.leaves (P := fun y => ∀ m, ∀ z ∈ y.2.2.procs m, Noted O γ (l ++ []) z)
        (party_leaves (P := fun k => ∀ m, ∀ z ∈ k.procs m, Noted O γ (l ++ []) z) wide fun e he => ?_)
      unfold handOff
      dsimp only
      split <;> (try split_ifs) <;> first | exact wide | exact fun _ => noted_set wide (wide n e he)
    | enrol i r =>
      refine same ?_
      simp only [shim]
      split_ifs <;> first | rfl | exact leaves_bind_all _ fun _ => by show (ite _ _ _ : _ × _ × Book c).2.2.procs = _; split_ifs <;> rfl
    | nonce i r =>
      refine same (party_leaves (P := fun k' => k'.procs = k.procs) rfl fun z _ => ?_)
      split_ifs
      · rintro (_ | m)
        · rfl
        · show (ite _ _ _ : _ × _ × Book c).2.2.procs = _
          split_ifs <;> rfl
      · rfl
    | take i r b =>
      refine same (party_leaves (P := fun k' => k'.procs = k.procs) rfl fun z _ => ?_)
      unfold take
      dsimp only
      split_ifs <;> (try split) <;> (try split_ifs) <;> (try split) <;> (try split_ifs) <;> (try split) <;>
        first | rfl | exact fun _ => rfl | exact fun v => by cases v <;> rfl
    | round1 i r msg b =>
      refine same (party_leaves (P := fun k' => k'.procs = k.procs) rfl fun z _ => ?_)
      unfold round1
      split <;> (try split_ifs) <;> (try split) <;> first | rfl | exact fun _ => rfl
    | round2 i r b =>
      refine same (party_leaves (P := fun k' => k'.procs = k.procs) rfl fun z _ => ?_)
      unfold round2
      split <;> (try split) <;> first | rfl | exact fun _ => rfl
    | round3 i r b =>
      refine same (party_leaves (P := fun k' => k'.procs = k.procs) rfl fun z _ => ?_)
      unfold round3
      split <;> (try split) <;> first | rfl | exact fun v => by cases v <;> rfl
theorem Stands.traced (h : Stands O key γ e l) : Traced O γ l e := by
  cases h with
  | waits h he s => exact (h.noted _ _ he).2 s
  | heard h he s u => exact (traced_hear (((h.noted _ _ he).2 (.inl s)).mono (List.subset_append_left _ _)) (by simp [Entry.hashes]) u).1
theorem le_fin {w a b : ℕ} (ha : a < 256 ^ w) (hb : b < 256 ^ w) (h : le w a = le w b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem rid_of {b b' : Bytes} (h : [ofFn (dig e.r), ofFn e.given.2, b] = [ofFn (dig e'.r), ofFn e'.given.2, b'])
    (n1 : e.t = c.size e.given.2 ∧ e.ns = fun a : Fin c.M => listed e.given.2 ((b.drop (64 * a)).take 64))
    (n2 : e'.t = c.size e'.given.2 ∧ e'.ns = fun a : Fin c.M => listed e'.given.2 ((b'.drop (64 * a)).take 64)) : e.rid = e'.rid := by
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h1, h2, rfl⟩ := h
  have big (r : Run c.p) : r.val < 256 ^ 64 := r.2.trans_le (c.caps.1.trans (by rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]))
  rw [dig, dig, ofFn_fix _ _ (by simp), ofFn_fix _ _ (by simp)] at h1
  rw [Entry.rid, Entry.rid, Fin.ext (le_fin (big _) (big _) h1), n1.2, n2.2, n1.1, n2.1, List.ofFn_injective h2]

theorem named_holds : Named := by
  intro c O key γ e l e' l' h h'
  refine or_iff_not_imp_left.2 fun no => ?_
  have hH : ∀ x ∈ l ++ l', ∀ y ∈ l ++ l', O.digest x.1 x.2 = O.digest y.1 y.2 → x = y :=
    fun x hx y hy d => by_contra fun ne => no ⟨x, hx, y, hy, ne, d⟩
  obtain ⟨b, bs, n1, r1, c1, w1⟩ := h.traced.mono (List.subset_append_left l l')
  obtain ⟨b', bs', n2, r2, c2, w2⟩ := h'.traced.mono (List.subset_append_right l l')
  have ok : Always false (skel c e'.t) := by unfold skel; exact always_batch c.g _ _ _ _ _ _
  have both (d : e.y.dg = e'.y.dg) : e.rid = e'.rid ∧ (skel c e'.t).run e.y.view ≍ (e.blank O key).map nil forget ∧
      (Silent (g := c.g) (skel c e'.t) (coinsOf γ e'.rid) e.y.view e'.y.view ∨
        Silent (g := c.g) (skel c e'.t) (coinsOf γ e'.rid) e'.y.view e.y.view) := by
    obtain ⟨x, rfl⟩ := c1.unique hH c2 d
    have r := rid_of x n1 n2
    have t : e.t = e'.t := congrArg Rid.task r
    rw [r, t] at w1
    exact ⟨r, by rw [blank_skel, t], (le_total _ _).imp (w1.along w2) (w2.along w1)⟩
  have sk' := (blank_skel (O := O) (key := key) e').symm
  refine ⟨fun d => rid_of (Prod.mk.inj (hH _ c1.first _ c2.first (List.ofFn_injective (r1.symm.trans (d.trans r2))))).2 n1 n2,
    fun f f' p p' s d => ?_, fun t f t' f' p p' s => ?_⟩
  · obtain ⟨r, sk, w⟩ := both d
    have t : e.t = e'.t := congrArg Rid.task r
    obtain ⟨j, r₀, t₀, ns, y, own, spent, seed⟩ := e
    dsimp only at t; subst t
    rw [p] at sk; rw [p'] at sk'
    rw [stg_map _ nil forget, stg_map _ nil forget] at s
    exact ⟨r, w.elim (fun w => echo_same ok w (eq_of_heq sk) sk' s) fun w => (echo_same ok w sk' (eq_of_heq sk) s.symm).symm⟩
  · have d : e.y.dg = e'.y.dg := by
      have := congrArg (·.2.headD []) s
      cases t <;> cases t' <;> exact this
    have apart {y y' : Helper c.g} {t t'} (s : coinInput y t = coinInput y' t') : (∃ i, t = .coin i) → t' ≠ .degree := by
      rintro ⟨i, rfl⟩ rfl
      exact absurd (congrArg Prod.fst s) (show label "coin" ≠ label "degree" by decide)
    obtain ⟨r, sk, w⟩ := both d
    have tt : e.t = e'.t := congrArg Rid.task r
    obtain ⟨j, r₀, t₀, ns, y, own, spent, seed⟩ := e
    dsimp only at tt; subst tt
    rw [p] at sk; rw [p'] at sk'
    have sk := eq_of_heq sk
    have v := w.elim (fun w => coin_same ok w sk sk' (apart s)) fun w => (coin_same ok w sk' sk (apart s.symm)).symm
    exact ⟨r, v, (Plan.coin.inj (sk.symm.trans (v ▸ sk'))).1⟩
end Refine.GyreHelpedBatch.Play
