import Refine.MoulinBlock.Proof.Game
import Common.Channels.Proof.GlueReal
/-! # The rounds of an attempt on code follow the model's, and so the two games are one -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold Common.Channels _root_.Moulin moulin_unaided moulin_mpc Finset Classical Function
open _root_.MoulinUnaided (Auth Attempt assemble Accepted)
open Refine.MoulinUnaided (Setup Setting Gives SentVIs Word must must_eq must_of KeyingFits Sized)
open Refine.MoulinUnaided.Code (firstMessage seed seedCheck weights rhoOf opened openedCheck accepted conforms batchCheck pickOf)
open _root_.Block Refine.Feed
open MoulinTracked.Signer (Slot row)
open IdealSigner (Oracle)
variable [g : Grade]
namespace Played
variable (σ : Setup) {i n : ℕ} {m : Machine} {E : Env Oracle Oracle.Answer} {κ : ℕ → Option Kept}

/-- The environment answers each question on H in one way. -/
def Feeds (E : Env Oracle Oracle.Answer) : Prop := ∀ {α α' : Type} {p : Prog Bytes (fun _ => Out) α} {Rel : α → α' → Prop}
  {f : (Bytes → Out) → α'} {g₀}, (∀ H, ∃ a, Gives H p a ∧ Rel a (f H)) →
  Near E ora Rel (p.via fun y => ora (.hash y)) ((fed g₀ p f).via fun y => ora (.hash y))
/-- Rounds 3 and 4 do not read the matrix. -/
theorem apart (me : Fetched) (first) (A A' : Mat) (a) :
    (∀ ρ d c dw W' v', (me.attempt first A a).openCheck ρ d c dw W' v' = (me.attempt first A' a).openCheck ρ d c dw W' v') ∧
    ∀ c ks σ', (me.attempt first A a).respond c ks σ' = (me.attempt first A' a).respond c ks σ' := by
  unfold Attempt.openCheck Attempt.respond Fetched.attempt
  exact ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩
variable (hE : Feeds E) (link : ∀ n, Holds i (m.runs n) (κ n))
include hE link
set_option maxRecDepth 4000 in
theorem near_online (sid a msg c L) (ok : σ.lenient ∨ Fits (m.got sid false) ∧ msg.length ≤ Usize.max) (kept : ∀ p, c = some p → ∃ y, κ n = some y ∧ m.got sid false = y.1 ∧
      m.loaded sid = some y.2.1 ∧ ∃ A H mu W', L.getLast? = some (.W W') ∧
      SentVIs (Kept.setting y a (y.2.1.task.first i) A) H mu W' p y.2.2) :
    Near E ora (Both i) (m.online i n sid a msg c L) (online σ i n m κ sid a msg c L) := by
  let _ := σ.ext σ.off
  have model := near_model (E := E) (n := n) link sid a msg c L
  unfold online
  cases hb : m.loaded sid with
  | none => unfold Machine.online; rw [hb]; exact .pure ⟨rfl, rfl, link⟩
  | some b =>
  dsimp only [Option.elim]
  split_ifs with bad
  · rw [other_eq σ m (ok.resolve_right fun h => bad.elim (· h.1) (not_lt.2 h.2))]; exact model
  obtain ⟨fit, short⟩ := not_or.1 bad
  replace fit := not_not.1 fit
  clear model
  unfold Machine.online
  rw [hb]
  refine Near.right _ fun A => ?_
  have mild {r} (h : ∀ sid a msg p L, r ≠ some (Run.online sid a msg (some p) L)) (n') : Holds i ((m.set n r).runs n') (κ n') :=
    (Mild.set (m' := m.set n r) rfl h).holds link n'
  split
  · dsimp only
    rw [must_eq (Code.openW_eq σ _ _ _ _ fit)]
    exact .right _ fun _ => .right _ fun _ => .pure ⟨rfl, rfl, mild (by simp)⟩
  · rename_i W'
    dsimp only
    let pk : PK := ⟨b.hold.key.1, A, b.hold.key.2⟩
    let x := (m.got sid false).attempt (b.task.first i) A a
    let Rel (r : Option (Pick × Fp)) (r' : Option (online.SentV × U64)) : Prop := ∃ H mu, Option.Rel (fun r' r =>
      SentVIs (Kept.setting (m.got sid false, b, r'.1) a (b.task.first i) A) H mu W' r.1 r'.1 ∧ Word r'.2 r.2) r' r
    have fedv := hE (Rel := Rel) (g₀ := σ.off) (p := digest call pk msg >>= fun mu => x.openV (b.task.first i) call row b.D.1 A mu W')
      (f := fun H => must (@Code.openV g σ (σ.ext H) (m.got sid false) (b.task.first i) pk a (b.dw a) b.D msg W')) fun H => by
        obtain ⟨mu, r, h1, h2, h3⟩ := must_of (@Code.openV_is g σ _ (b.task.first i) pk a b.D (b.dw a) (σ.ext H) fit H
          (σ.reads H) msg (not_lt.1 short) W')
        exact ⟨r, h1.bind h2, H, mu, h3⟩
    rw [via_bind, ← digest_via] at fedv
    simp only [← openV_via] at fedv
    show Near E ora _ (digest _ pk msg >>= fun mu => x.openV _ _ _ _ _ mu W' >>= _) _
    rw [← LawfulMonad.bind_assoc]
    refine fedv.bind ?_
    rintro r r' ⟨H, mu, h⟩
    cases h with
    | none => exact .pure ⟨rfl, rfl, mild (by simp)⟩
    | @some r' r h =>
      obtain ⟨s, v⟩ := r'; obtain ⟨p, v₀⟩ := r
      dsimp only at h ⊢
      rw [h.2.cast, MoulinUnaided.PickIs.pickOf h.1.pick.holds]
      refine .right _ fun _ => .pure ⟨rfl, rfl, fun n' => ?_⟩
      by_cases e : n' = n
      · subst e
        rintro sid' a' msg' p' L' e' y hy
        simp only [Machine.set, update_self, Option.some.injEq, Run.online.injEq, Option.mem_def] at e' hy
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e'
        subst hy
        exact ⟨A, H, mu, W', rfl, h.1⟩
      · show Holds i (update m.runs n _ n') (update κ n _ n')
        rw [update_of_ne e, update_of_ne e]; exact link n'
  · rename_i v' W' p
    obtain ⟨⟨me, b', s⟩, h1, rfl, h3, A₀, H, mu, W₀, h4, h5⟩ := kept p rfl
    obtain rfl : b' = b := Option.some.inj (h3.symm.trans hb)
    obtain rfl : W₀ = W' := by simpa using h4.symm
    rw [h1]
    dsimp only
    have e : must (Code.openCheck σ s v') = _ := must_eq (Code.openCheck_eq σ h5 rfl v')
    rw [e, (apart _ _ A A₀ a).1]
    refine .right _ fun _ => .pure ⟨rfl, rfl, fun n' => ?_⟩
    by_cases e : n' = n
    · subst e
      rintro sid' a' msg' p' L' e' y' hy
      simp only [Machine.set, update_self, Option.some.injEq, Run.online.injEq] at e'
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e'
      obtain rfl := Option.some.inj (h1.symm.trans hy)
      exact ⟨A₀, H, mu, W₀, rfl, h5⟩
    · show Holds i (update m.runs n _ n') _
      rw [update_of_ne e]; exact link n'
  · rename_i σ' v' W' p
    obtain ⟨⟨me, b', s⟩, h1, rfl, h3, A₀, H, mu, W₀, h4, h5⟩ := kept p rfl
    obtain rfl : b' = b := Option.some.inj (h3.symm.trans hb)
    rw [h1]
    dsimp only
    have e (l x y) : must (Code.respond σ (m.got sid false) s v' σ' l x y) = _ :=
      must_eq (Code.respond_eq σ h5 rfl rfl _ v' σ' l x y)
    rw [e, sq_eq, (apart _ _ A A₀ a).2]
    exact .right _ fun _ => .pure ⟨rfl, rfl, mild (by simp)⟩
  · rename_i h₁ h₂ h₃ h₄
    dsimp only
    split
    · exact (h₁ rfl).elim
    · exact (h₂ _ rfl).elim
    · exact (h₃ _ _ _ rfl rfl).elim
    · exact (h₄ _ _ _ _ rfl rfl).elim
    · exact .pure ⟨rfl, rfl, link⟩
theorem near_later {sid a msg c L} (x : In) (run : m.runs n = some (.online sid a msg c L))
    (ok : σ.lenient ∨ (Fits (m.got sid false) ∧ msg.length ≤ Usize.max) ∧
      (c.isSome → ∃ x ∈ κ n, m.got sid false = x.1 ∧ m.loaded sid = some x.2.1)) :
    Near E ora (Both i) (m.online i n sid a msg c (x :: L)) (later σ i n m κ sid a msg c (x :: L)) := by
  unfold later
  split_ifs with h
  · rw [other_eq σ m (ok.resolve_right fun k => h.2 (k.2 h.1))]; exact near_model link _ _ _ _ _
  refine near_online σ hE link _ _ _ _ _ (ok.imp_right And.left) ?_
  rintro p rfl
  obtain ⟨y, hy, h1, h2⟩ := not_not.1 fun e => h ⟨rfl, e⟩
  obtain ⟨A, H, mu, W', h3, h4⟩ := link n _ _ _ _ _ run y hy
  refine ⟨y, hy, h1, h2, A, H, mu, W', ?_, h4⟩
  cases L with
  | nil => cases h3
  | cons z L => exact h3
omit hE in
theorem near_quiet : Near E ora (Both i) m.quiet (keeping κ m.quiet) := .pure ⟨rfl, rfl, link⟩
omit hE in
theorem near_fetch {sid t new} {f k : Option Machine → Machine.Result} (e : ∀ r, f r = k r) (none : k none = m.quiet)
    (h : ∀ m', m'.runs = m.runs → Always (fun y => Mild n m y.2) (k (some m'))) :
    Near E ora (Both i) (m.fetch sid t new >>= k) (keeping κ (m.fetch sid t new >>= f)) := by
  rw [funext e]
  refine near_mild (n := n) link (Always.bind (fun r hr => ?_) (fetch_runs sid t new))
  cases r with
  | none => rw [none]; exact Mild.same rfl
  | some m' => exact h m' (hr m' rfl)
theorem near_gather (key msg pub W' Z) (ok : σ.lenient ∨ msg.length ≤ Usize.max) :
    Near E ora (Both i) (m.gather n key msg pub W' Z) (gather σ n m κ key msg pub W' Z) := by
  have mild (n') : Holds i ((m.set n none).runs n') (κ n') := (Mild.set (m' := m.set n none) rfl (by simp)).holds link n'
  unfold gather
  split_ifs with long
  · rw [other_eq σ m (ok.resolve_right (not_le.2 long))]
    refine near_keeping i fun A => Always.any (fun mu => Always.any (fun p => ?_) (pick _ A mu _)) (digest _ ⟨key.1, A, key.2⟩ msg)
    cases p with
    | none => exact link
    | some p => exact Always.any (fun _ => by exact mild) (assemble _ _ msg p W' _ _ Z)
  refine Near.right _ fun A => ?_
  have fedv := hE (Rel := Eq) (g₀ := σ.off) (f := fun H => must (@Code.gather g σ (σ.ext H) ⟨key.1, A, key.2⟩ pub msg W' Z)) fun H =>
    ⟨_, must_of (@Code.gather_is g σ ⟨key.1, A, key.2⟩ (σ.ext H) H (σ.reads H) msg (not_lt.1 long) pub W' Z), rfl⟩
  refine Near.of_left (q := _ >>= fun r : Option (Option Sig) => match r with
    | some y => pure ((none, y.toList.map (Note.signature (τ := τ))), m.set n none)
    | none => m.quiet) (Eq.ndrec (Feed.Alike.refl _) ?_) (fedv.bind ?_)
  · simp only [via_bind, ← digest_via, LawfulMonad.bind_assoc]
    refine bind_congr fun mu => ?_
    rw [← pick_via]
    refine bind_congr fun p => ?_
    cases p with
    | none => rfl
    | some p => simp only [Option.mapM, via_map, ← assemble_via, bind_map_left]; rfl
  · rintro r _ rfl
    cases r with
    | none => exact near_quiet link
    | some y => exact .pure ⟨rfl, rfl, mild⟩
theorem near_start (ok : σ.lenient) (c : Command τ) : Near E ora (Both i) (m.start i n c) (start σ i n m κ c) := by
  unfold start
  split
  · exact near_fetch link (fun r => by cases r; exacts [rfl, keying_eq _ _ _ _ _ _ _ (.inl ok)]) rfl fun _ e => keying_mild e _ _ _
  · split_ifs with hx
    · rw [Block.Machine.start, if_pos hx]
      exact near_fetch link (fun r => by cases r; exacts [rfl, keying_eq _ _ _ _ _ _ _ (.inl ok)]) rfl fun _ e => keying_mild e _ _ _
    · rw [Block.Machine.start, if_neg hx]; exact near_quiet link
  · rw [Block.Machine.start]
    cases m.stored _ with
    | none => exact near_quiet link
    | some x =>
      exact near_fetch link (fun r => by cases r; exacts [rfl, batch_eq _ _ _ _ _ _ _ _ _ (.inl ok)]) rfl fun _ e => batch_mild e _ _ _ _ _
  · rw [Block.Machine.start]
    split_ifs
    · refine near_online σ hE ?_ _ _ _ _ _ (.inl ok) fun _ h => absurd h (by simp)
      exact link
    · exact near_quiet link
  · rename_i h₁ h₂ h₃ h₄
    refine near_mild (n := n) link ?_
    unfold Block.Machine.start
    split
    · exact (h₁ _ _ rfl).elim
    · exact Mild.set rfl (by simp)
    · exact (h₂ _ _ _ _ _ rfl).elim
    · split_ifs
      exacts [fun _ => Mild.same rfl, Mild.same rfl]
    · exact (h₃ _ _ _ _ rfl).elim
    · exact (h₄ _ _ _ _ _ rfl).elim
    · exact Mild.set rfl (by simp)
    · exact Mild.same rfl
theorem near_step (ok : σ.lenient) (x : Command τ ⊕ In) : Near E ora (Both i) (m.step i n x) (step σ i n m κ x) := by
  cases x with
  | inl c => exact near_start σ hE link ok c
  | inr x =>
    unfold step Block.Machine.step
    dsimp only
    cases run : m.runs n with
    | none => exact near_quiet link
    | some r =>
      cases r with
      | keying sid t L => dsimp only; rw [keying_eq _ _ _ _ _ _ _ (.inl ok)]; exact near_mild link (keying_mild rfl _ _ _)
      | joining sid t h b =>
        cases x <;> first | exact near_quiet link | (dsimp only; rw [join_eq _ _ _ _ _ _ _ _ (.inl ok)]; exact near_mild link (join_mild _ _ _ _ _))
      | batch sid t old h L => dsimp only; rw [batch_eq _ _ _ _ _ _ _ _ _ (.inl ok)]; exact near_mild link (batch_mild rfl _ _ _ _ _)
      | online sid a msg c L => exact near_later σ hE link x run (.inl ok)
      | gathering key msg => cases x <;> first | exact near_quiet link | exact near_gather σ hE link _ _ _ _ _ (.inl ok)
end Played

omit g in
theorem sameGame : SameGame := fun σ Q C E ok hE =>
  adv_onBoard Q _ _ (Link := fun i => Played.Link i) E (fun _ _ => ⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩)
    (fun _ _ x _ s h => by
      obtain ⟨m, κ⟩ := s; obtain ⟨rfl, h⟩ := h
      refine Played.near_step σ ?_ h ok x
      rcases hE with rfl | ⟨t, rfl⟩
      exacts [fun h => near_fed _ h, fun h => near_fed_fixed t _ h]) C
omit g in
theorem sameWire : SameWire := fun σ f Q C A ok => by
  have e : modelWith (onWire σ f Q) (wired (model Q)) = capped _ Q := by
    simp only [modelWith, wired, model, capped, started_plain, started_back]
    congr 1
    funext w i n x
    cases x <;> simp
  rw [← e]
  exact unanswered_eq (Follows.onWire (P := protocol Q) (Rel := fun i => Played.Link i)
    (fun _ _ => ⟨rfl, fun _ _ _ _ _ _ _ _ h => absurd h (by simp)⟩) fun _ _ x _ _ s h => by
      obtain ⟨m, κ⟩ := s; obtain ⟨rfl, h⟩ := h; exact Played.near_step σ (fun h => near_fed _ h) h ok x) (fun _ _ k => k) C 4 A
theorem within {σ Q A N n M α} (h : Counted σ Q A N n M) (a : 1 < α) (a' : α ≤ 2 ^ 16) (few : n + 510 * M ≤ 2 ^ 256) :
    Within Q ((onCode σ Q).relay A) α n M := ⟨h.2.2.2.1, a, a',
  fun _ => (calls_relay (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _).2 _ (h.2.2.2.2.1 _),
  fun _ => (calls_relay (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _).2 _ (h.2.2.2.2.2 _), few⟩
theorem bounded_of {N l} (secure : Secure N l) : Bounded N l := fun σ Q C A α n M h a a' few =>
  (sameGame σ Q C _ h.1 (.inl rfl)).1 A ▸ secure Q C _ α n M h.2.1 h.2.2.1 (within h a a' few)
theorem figured_of {N κ p e} (small : Small) (hN : N ≤ 2 ^ 64) (figure : Block.InNumbers N κ p e) : Figured N κ p e :=
  fun σ Q C A n M h r few => by
    have x := small Q n M h.2.2.2.1 r (h.2.1.trans hN) h.2.2.1 few
    have y := figure Q C _ n M r h.2.1 h.2.2.1 (within h (by norm_num) (by norm_num) (by omega)) few
    rw [(sameGame σ Q C _ h.1 (.inl rfl)).1 A]
    exact ⟨y.1.trans (by gcongr), y.2.trans (by gcongr)⟩
theorem wired_of {N l} (secure : Wire.Secure N l) : Wired N l := fun σ f Q C A α n M ok a b w =>
  sameWire σ f Q C A ok ▸ secure f Q C _ α n M a b w
omit g
theorem carriedOnWire_of (h : Wire.Lines) : CarriedOnWire :=
  ⟨⟨@wired_of ⟨.small⟩ _ _ h.1.1, @wired_of ⟨.small⟩ _ _ h.1.2⟩, @wired_of ⟨.large⟩ _ _ h.2.1, @wired_of ⟨.large⟩ _ _ h.2.2⟩
theorem carried_of (narrow : Lines) (wide : WideLines) : Carried :=
  ⟨⟨@bounded_of ⟨.small⟩ _ _ narrow.1, @bounded_of ⟨.small⟩ _ _ narrow.2⟩, @bounded_of ⟨.large⟩ _ _ wide.1, @bounded_of ⟨.large⟩ _ _ wide.2⟩
theorem inNumbers_of (small : Small) (h : Block.Figure) : InNumbers :=
  ⟨⟨@figured_of ⟨.small⟩ _ _ _ _ small (by norm_num) h.1.1, @figured_of ⟨.small⟩ _ _ _ _ small le_rfl h.1.2⟩,
    @figured_of ⟨.large⟩ _ _ _ _ small (by norm_num) h.2.1, @figured_of ⟨.large⟩ _ _ _ _ small le_rfl h.2.2⟩
end Refine.MoulinBlock
