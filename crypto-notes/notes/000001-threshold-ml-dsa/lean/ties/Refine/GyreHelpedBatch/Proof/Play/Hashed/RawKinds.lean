import Refine.GyreHelpedBatch.Statement.Play.Raw
import Refine.GyreHelpedBatch.Proof.Play.Hashed.KeysMid
/-! # The game between reads each label in one way -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Raw
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Guess
variable {c : Scene} {α β : Type}

def Point.Right : Point → Prop | .dig z => kind z.1 = .dig | .mac z => kind z.1 = .mac | .val z => kind z.1 = .val
def Right : Spot c → Prop
  | .dig z => kind z.1 = .dig | .mac z => kind z.1 = .mac | .front z | .back z => kind z.1 = .val | .hid _ z => Point.Right z
def wrong : Call c → Bool | .inl _ => false | .inr (.inl z) => decide (¬ Point.Right z) | .inr (.inr x) => decide (¬ Point.Right x.2)
instance : DecidableEq Kind := fun a b => by cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse nofun
theorem kinds : (∀ s ∈ ["deal", "hand-off", "pad", "draw", "lock", "coin", "degree"], kind (label s) = .val) ∧
    (∀ s ∈ ["echo", "mac"], kind (label s) = .mac) ∧
    ∀ s ∈ ["label", "batch", "common", "attempt", "reply", "nonce", "signer-nonce"], kind (label s) = .dig := by
  refine ⟨fun s h => if_pos (List.mem_map_of_mem h), fun s h => ?_, fun s h => ?_⟩
  · rw [kind, if_neg (by revert s; decide), if_pos (List.mem_map_of_mem h)]
  · rw [kind, if_neg (by revert s; decide), if_neg (by revert s; decide)]
theorem isVal {s} (h : s ∈ ["deal", "hand-off", "pad", "draw", "lock", "coin", "degree"] := by decide) : kind (label s) = .val := kinds.1 s h
theorem isMac {s} (h : s ∈ ["echo", "mac"] := by decide) : kind (label s) = .mac := kinds.2.1 s h
theorem isDig {s} (h : s ∈ ["label", "batch", "common", "attempt", "reply", "nonce", "signer-nonce"] := by decide) :
  kind (label s) = .dig := kinds.2.2 s h
attribute [local irreducible] kind

/-! ## The reduction's calls -/
abbrev Fair (p : Steps c α) : Prop := p.Calls wrong 0
theorem Fair.bind {p : Steps c α} {f : α → Steps c β} (h : Fair p) (hf : ∀ a, Fair (f a)) : Fair (p >>= f) := Prog.Calls.bind h hf
theorem fair_play (mv : Move c.p lock) : Fair (play mv) := .call_zero rfl 0
theorem fair_moves (p : Moves c α) : Fair (moves p) :=
  Prog.Calls.via (k := 1) (o := fun _ => false) (fun mv => fair_play mv) (Prog.Calls.none p 0)
theorem fair_look {z : Point} (h : Point.Right z) : Fair (c := c) (look z) :=
  .call_zero (o := wrong) (x := .inr (.inl z)) (by simp only [wrong, h, not_true_eq_false, decide_false]) 0
theorem fair_keep {r : Run c.p} {z} (h : Point.Right z) : Fair (keep r z) :=
  .call_zero (o := wrong) (x := .inr (.inr (r, z))) (by simp only [wrong, h, not_true_eq_false, decide_false]) 0
theorem fair_fetch {r : Run c.p} {l : List (Point × Bool)} (h : ∀ x ∈ l, Point.Right x.1) : Fair (fetch r l) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨z, b⟩ := x
    refine Fair.bind ?_ fun _ => (ih fun y hy => h y (List.mem_cons_of_mem _ hy)).map
    cases b
    exacts [fair_look (h _ List.mem_cons_self), fair_keep (h _ List.mem_cons_self)]
theorem fair_hashed (k : Notes c) {z : Inp} (h : kind z.1 = .dig) : Fair (hashed k z) := (fair_look (z := .dig z) h).bind fun _ => trivial
variable (key : Keys c) (n : ℕ) (e : Entry c) (k : Notes c)
theorem bought_right : ∀ x ∈ bought key e, Point.Right x.1 := by
  intro x hx
  simp only [bought, List.mem_flatMap, List.mem_map] at hx
  obtain ⟨t, -, u, -, b, -, y, -, rfl⟩ := hx
  exact isVal
theorem echo_right (σ out) (l : List (Fin c.M)) : ∀ x ∈ l.map (echoAt key e σ out), Point.Right x.1 := by
  intro x hx
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
  exact isMac
theorem both_right {l l' : List (Point × Bool)} (h : ∀ x ∈ l, Point.Right x.1) (h' : ∀ x ∈ l', Point.Right x.1) :
    ∀ x ∈ l ++ l', Point.Right x.1 := fun x hx => (List.mem_append.1 hx).elim (h x) (h' x)
theorem fair_hear (b) : Fair (hear key n e k b) := by
  unfold hear
  dsimp only
  have tail' (P : Prop) [Decidable P] (σ l) {β} {f : _ → Steps c β} (hf : ∀ T, Fair (f T)) :
      Fair (fetch e.r (bought key e ++ if P then List.map (echoAt key e σ false) l else []) >>= f) :=
    (fair_fetch (both_right (bought_right key e) (by split_ifs; exacts [echo_right key e _ _ _, by simp]))).bind hf
  split
  all_goals (try split)
  all_goals first
    | exact (fair_hashed k (isDig (s := "common"))).bind fun _ => by apply tail'; exact fun _ => (fair_moves _).map
    | exact Fair.bind (p := pure _) trivial fun _ => by apply tail'; exact fun _ => (fair_moves _).map
theorem fair_speak : Fair (speak key n e) := by
  unfold speak
  refine Fair.bind (fair_fetch (both_right (bought_right key e) ?_)) fun _ => fair_moves _
  split
  · split_ifs
    exacts [by simp, echo_right key e _ _ _]
  · exact echo_right key e _ _ _
  · simp
theorem fair_round (ν b) : Fair (round key n e k ν b) := by
  have send (e' : Entry c) {f : _ → Steps c (Except Abort Bytes × Notes c)} (hf : ∀ r, Fair (f r)) : Fair (speak key n e' >>= f) :=
    (fair_speak key n e').bind hf
  unfold round
  dsimp only
  split
  · trivial
  · split_ifs
    · trivial
    · trivial
    refine (fair_hashed _ isDig).bind fun _ => (fair_play _).bind fun _ => ?_
    apply send
    intro r; split <;> trivial
  · refine (fair_hear key n e k b).bind fun y => ?_
    split
    · refine (fair_moves _).bind fun x => ?_
      apply send
      intro r; split <;> trivial
    · trivial
  · trivial
  · trivial
theorem fair_handOff (b) : Fair (handOff key n e k b) := by
  unfold handOff
  dsimp only
  split
  · exact True.intro
  · refine .ite True.intro ?_
    refine (fair_hashed _ isDig).bind fun _ => (fair_fetch (both_right ?_ ?_)).bind fun _ => (fair_play _).bind fun _ => True.intro
    · intro x hx
      obtain ⟨g, -, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact isVal
    · intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact isMac
  · exact True.intro
variable (i : Fin c.N) (r : Run c.p) (z : Holder c)
theorem fair_take (b) : Fair (take key i r z k b) := by
  unfold take
  dsimp only
  split
  · exact True.intro
  refine .ite True.intro ?_
  split
  · exact True.intro
  refine .ite True.intro ?_
  refine (fair_hashed _ isDig).bind fun _ => ?_
  split
  · exact (fair_play _).bind fun _ => True.intro
  refine (fair_fetch (both_right ?_ ?_)).bind fun _ => ?_
  · intro x hx
    obtain ⟨g, -, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact isVal
  · intro x hx
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact isMac
  · exact .ite ((fair_play _).bind fun _ => True.intro) ((fair_play _).bind fun _ => True.intro)
theorem fair_linked (nm msg l) : Fair (linked k nm msg l) := by
  induction l with
  | nil => exact (fair_hashed _ isDig).bind fun _ => True.intro
  | cons x l ih => exact ih.bind fun _ => (fair_hashed _ isDig).bind fun _ => True.intro
theorem fair_forward (nm S msg replies mv held out goes) : Fair (forward key i r z k nm S msg replies mv held out goes) := by
  refine (fair_play _).bind fun _ => .ite ((fair_linked ..).bind fun _ => (fair_fetch fun x hx => ?_).bind fun _ => True.intro) True.intro
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact isVal
theorem fair_coinAt (x) : Fair (coinAt k x) := coinAt_cases k x (fun _ => True.intro) (fun _ _ _ => (fair_play _).map)
  fun _ _ _ _ _ _ => (fair_play _).bind fun _ => .ite (fair_play _).map True.intro
theorem fair_party {δ : Type} {x : Option δ} {fits room} {f : δ → Steps c _} (h : ∀ y, Fair (f y)) : Fair (toParty k x fits room f) := by
  unfold toParty
  split
  · exact .ite True.intro (.ite (h _) True.intro)
  · exact True.intro
theorem fair_ask (a) : Fair (shim key (.inl a) k) := by
  obtain ⟨a, ha⟩ := a
  cases a with
  | model mv => exact (fair_moves _).map
  | start j r t =>
    refine .ite True.intro ((fair_play _).bind fun v => ?_)
    split
    · exact (fair_keep (z := .dig (label "nonce", _)) (isDig (s := "nonce"))).bind fun _ => True.intro
    · exact True.intro
  | enrol i r => exact .ite True.intro (fair_moves _).map
  | round n b => exact fair_party k fun e => fair_round ..
  | handOff n b => exact fair_party k fun e => fair_handOff ..
  | nonce i r => exact fair_party k fun z => (fair_play _).bind fun _ =>
      (fair_keep (z := .dig (label "signer-nonce", _)) (isDig (s := "signer-nonce"))).bind fun _ => True.intro
  | take i r b => exact fair_party k fun z => fair_take ..
  | round1 i r msg b =>
    refine fair_party k fun z => ?_
    unfold round1
    split <;> (try split) <;> (try split) <;> first | exact True.intro | exact fair_forward ..
  | round2 i r b =>
    refine fair_party k fun z => ?_
    unfold round2
    split <;> (try split) <;> (try split) <;> first | exact True.intro | exact fair_forward ..
  | round3 i r b =>
    refine fair_party k fun z => ?_
    unfold round3
    split <;> (try split) <;> (try split) <;> first | exact True.intro | exact fair_forward ..

/-! ## The spots -/
abbrev Kept (p : Traced c α) : Prop := Tame Right p
theorem kept_dig {z : Inp} (h : kind z.1 = .dig) : Kept (c := c) (use (.dig z)) := .use h nofun
theorem kept_own {x} (h : wrong (c := c) (.inr x) = false) : Kept (own x) := by
  rcases x with (z | z | z) | x
  · exact .use (not_not.1 (@of_decide_eq_false _ (_) h)) nofun
  · exact .use (not_not.1 (@of_decide_eq_false _ (_) h)) nofun
  · exact .back (not_not.1 (@of_decide_eq_false _ (_) h)) (fun s => congrArg (· <$> _) (funext fun v => lead_le le_rfl v _ s))
      fun _ => (Tame.use (o := Right) (s := .front z) (not_not.1 (@of_decide_eq_false _ (_) h)) nofun).map _
  · exact .use (not_not.1 (@of_decide_eq_false _ (_) h)) nofun
theorem kept_hidden (ρ : Option (Run c.p)) {z : Inp} (h : kind z.1 = .val) : Kept (hidden ρ z) := by
  cases ρ
  · exact .draw _
  · exact .fresh h nofun
theorem kept_frontAt {n} (hn : n ≠ 0) (z) : Kept (c := c) (frontAt n z) := by
  unfold frontAt
  split
  · rename_i h
    refine (Tame.fresh (o := Right) (s := .front z) (show kind z.1 = .val from ?_) nofun).map _
    unfold cut at h
    split_ifs at h with a b
    · rcases a with a | a <;> exact a ▸ isVal
    · exact b ▸ isVal
    · exact absurd h.symm hn
  · exact .draw _
theorem kept_digAt {z : Inp} (h : kind z.1 = .dig) : Kept (c := c) (digAt z) := (kept_dig h).map _
theorem kept_linkAt (n msg l) : Kept (c := c) (linkAt n msg l) := by
  induction l with
  | nil => exact kept_digAt isDig
  | cons x l ih => exact ih.bind fun _ => kept_digAt isDig
structure Good (w : Where c) : Prop where
  coinIn : ∀ V t, Kept (w.coinIn V t)
  lockIn : ∀ y, Kept (w.lockIn y)
  labelIn : Kept w.labelIn
  link : Kept w.link
  rid : Kept w.rid
theorem good_none : Good (Where.none (c := c)) := ⟨fun _ _ => .pure _, fun _ => .pure _, .pure _, .pure _, .pure _⟩
theorem Good.raw {w : Where c} (h : Good w) (x) : Kept (w.raw x) := by
  rcases x with ⟨y | y, t⟩ | y | ⟨lab, g, a, j⟩ | d | d | d
  · exact (h.coinIn _ _).bind fun _ => kept_frontAt (by decide) _
  · exact .draw _
  · exact (h.lockIn _).bind fun _ => kept_frontAt (by decide) _
  · refine h.labelIn.bind fun l => ?_
    cases l
    · exact .draw _
    · exact (kept_hidden _ isVal).map _
  all_goals exact h.link.bind fun _ => .each fun _ => .each fun _ => .ite ((kept_hidden _ isVal).map _) (.draw _)
variable (ω : Table c.p lock)
theorem kept_back {w : Where c} (h : Good w) (mv B) : Kept (back ω w mv B) := by
  have plain {α : Type} (p : Act c.p lock W.Q W.R α) (T) : Kept (serveT (cached w) p T) := Tame.serve (no := fun _ => false) (fun x T _ => by
    rcases x with y | x
    · exact y.elim
    · simp only [cached]
      split
      · exact .pure _
      · exact (h.raw x).map _) (Prog.Calls.none p 0) T
  cases mv with
  | join n ns =>
    refine (plain _ _).bind fun y => ?_
    split
    · exact h.rid.bind fun _ => (Tame.foldlM (fun _ _ => .ite (.pure _) ((kept_hidden _ isVal).map _)) _ _).bind fun _ => .pure _
    · exact .pure _
  | round3 a j psi psi' =>
    simp only [back]
    split
    · exact h.link.bind fun _ => (kept_hidden _ isVal).bind fun _ => (Tame.flag _).bind fun _ => (Tame.pure _).bind fun _ =>
        (plain _ _).bind fun _ => .pure _
    · exact (Tame.pure _).bind fun _ => (plain _ _).bind fun _ => .pure _
  | _ => exact (plain _ _).bind fun _ => .pure _
theorem good_whereOf (x : Hashed.Query c) : Good (whereOf key k x) := by
  have n := good_none (c := c)
  unfold whereOf
  split
  · exact { n with lockIn := fun _ => .pure _, coinIn := fun _ _ => .pure _ }
  · split
    · refine { n with rid := kept_digAt isDig, coinIn := fun _ _ => ?_ }
      dsimp only
      split <;> first | exact (kept_digAt isDig).bind fun _ => .pure _ | exact (Tame.pure _).bind fun _ => .pure _
    · exact n
  · split
    · exact { n with labelIn := (kept_dig isDig).map _ }
    · exact n
  · split
    · exact { n with link := kept_linkAt .. }
    · exact n
  · split
    · split
      · exact { n with link := kept_linkAt .. }
      · exact n
    · exact n
  · split
    · split
      · exact { n with link := kept_linkAt .., lockIn := fun _ => (kept_linkAt ..).map _ }
      · exact n
    · exact n
  · exact n
theorem kept_probe (r : Run c.p) {z : Inp} (h : kind z.1 = .mac) (v) : Kept (probe r z v) := by
  have : probe r z v = fun t => (if Spot.hid r (.mac z) ∈ t.read then fun t => pure ((), { t with twice := True }) else
      (do let u : Fin 32 → Fin 256 ← use (.hid r (.mac z)); flag fun _ => ofFn u = v) : Traced c Unit) t := by
    funext t; unfold probe; split <;> rfl
  rw [this]
  exact Tame.dep _ fun _ => .ite (.set (fun t => { t with twice := True }) fun _ => ⟨rfl, rfl, fun _ => True.intro⟩)
    ((Tame.use (s := .hid r (.mac z)) h nofun).bind fun _ => .flag _)
theorem kept_probes (x : Hashed.Query c) : Kept (probes key k x) := by
  unfold probes
  split
  · split
    · refine .ite ?_ (.pure _)
      split
      · split
        · exact kept_probe _ isMac _
        · exact .pure _
      · exact .pure _
    · exact .pure _
  · split
    · refine .ite ?_ (.pure _)
      split
      · refine (kept_dig isDig).bind fun _ => (Tame.loop (fun a _ => ?_) _).bind fun _ => kept_probe _ isMac _
        by_cases ha : a ∈ c.Ch
        · rw [decide_eq_false (not_not.2 ha)]
          exact (Tame.use (o := Right) (s := .mac (label "mac", _)) (isMac (s := "mac")) nofun).map _
        · rw [decide_eq_true ha]
          exact (Tame.use (o := Right) (s := .hid _ (.mac (label "mac", _))) (isMac (s := "mac")) nofun).map _
      · exact .pure _
    · exact .pure _
  · exact .pure _
theorem kept_serve {w : Where c} (h : Good w) (x B) (hx : wrong x = false) : Kept (serve ω w x B) := by
  rcases x with mv | x
  · exact kept_back ω h mv B
  · exact (kept_own hx).map _
theorem kept_streamAt {x : Inp} (hx : kind x.1 = .val) (B) : Kept (streamAt ω key k x B) := by
  have w := good_whereOf key k (.inr (.val x))
  unfold streamAt
  extract_lets w'
  generalize some? _ = u
  rcases u with _ | y
  · refine Tame.serve_of (kept_serve ω w) (fair_coinAt k x) (coinAt_cut k x) (fun y hy => ?_) B
    obtain ⟨⟨_ | v, k'⟩, B'⟩ := y
    · exact .back hx (fun s => congrArg (· <$> _) (funext fun f => by rw [← lead_le le_rfl]))
        fun _ => (Tame.use (o := Right) (s := .front x) hx nofun).map _
    · exact .back hx (fun s => by show pure _ = pure _; rw [← lead_le (hy rfl).le]) fun _ => .pure _
  · exact (kept_back ω w _ _).bind fun _ => .back hx (fun s => by show pure _ = pure _; rw [← lead_le (cut_le x)]) fun _ => .pure _
/-- The forger's calls at a value that the label does not stand for. -/
def off : Hashed.Query c → Bool | .inl _ => false | .inr z => decide (¬ Point.Right z)
theorem kept_step (x : Hashed.Query c) (st) (h : off x = false) : Kept (step ω key x st) := by
  refine (kept_probes ..).bind fun _ => Tame.bind ?_ fun _ => (Tame.note _).bind fun _ => (Tame.flag _).bind fun _ => .pure _
  rcases x with a | (x | x | x)
  · exact Tame.serve (kept_serve ω (good_whereOf ..)) (fair_ask key st.1 a) _
  · exact Tame.serve (kept_serve ω (good_whereOf ..)) (fair_hashed st.1 (not_not.1 (@of_decide_eq_false _ (_) h))) _
  · exact Tame.serve (kept_serve ω (good_whereOf ..)) (fair_look (z := .mac x) (not_not.1 (@of_decide_eq_false _ (_) h))).map _
  · exact kept_streamAt key st.1 ω (not_not.1 (@of_decide_eq_false _ (_) h)) st.2

theorem tame_calls {o : Spot c → Prop} {p : Traced c α} (h : Tame o p) (t) : (p t).Calls (fun x => decide (¬ o x.1)) 0 := by
  induction h generalizing t with
  | pure a => trivial
  | bind _ _ ih ih' => exact Prog.Calls.bind (ih t) fun r => ih' r.1 r.2
  | use hs => exact ⟨by simp [hs], fun _ => trivial⟩
  | back hs _ _ ih => exact ⟨by simp [hs], fun v => (ih v _).mono (Nat.zero_le _)⟩
  | fresh hs => exact ⟨by simp [hs], fun _ => trivial⟩
  | draw l => exact fun _ => trivial
  | set => trivial
  | dep q _ ih => exact ih t t
end Refine.GyreHelpedBatch.Play.Hashed.Raw
