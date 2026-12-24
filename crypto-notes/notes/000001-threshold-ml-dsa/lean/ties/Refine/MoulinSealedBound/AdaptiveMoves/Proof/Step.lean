import Refine.MoulinSealedBound.AdaptiveMoves.Proof.Machine
import Refine.MoulinSealedBound.Moves.Proof.Whole
/-! # One step keeps the relation between the code and the memory of the game on bytes -/
noncomputable section
namespace Refine.MoulinSealedBound.AdaptiveMoves
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Making
open MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Same (upBidden downTable upHandle upRing upRecord upPurse upState Fills SameStep)
open MoulinMajority (Fun Vals fixedPoint collision)
open MoulinMajority.Adaptive (Setup Party KeyInfo lossFalls forgerFallsLate)
open MoulinMajority.Adaptive.Sessions (types)
open MoulinMajority.Adaptive.Sealed (oldTypes upRequest)
open Refine.Moulin (Tables Rest upper part)
open Moulin.Proof.Box (Ora)
open Aeneas.Std moulin_majority
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes (block)
open Refine.MoulinSealedBound.Moves (Grows Lasts wishes)
variable {G : Setup}

/-- The step of the static machine, as the static game serves it. -/
theorem static_fixed {S : MoulinMajority.Setup} (M : Moves.Machine S) (b : Moves.Wallet S) (hp : b.pk = M.pk) (d : MoulinMajority.Sealed.OnBytes.Moves.Desk S) (n x bad u) :
    fixed M.octet (((MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes M.T M.X.K S).step M.i n x () ((((M.spare, M.hedge), d), b.toPurse), b.tops)).serve ((MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes M.T M.X.K S).link bad M.i) u) =
      .pure ((let z := M.runs b (d.step M.i (MoulinMajority.Sealed.OnBytes.Moves.Making.wire S) (M.ordered d x)); ((z.1.1, []), (((M.spare, M.hedge), z.1.2), z.2.toPurse), z.2.tops)), u) := by
  have plain {β : Type} (p : MoulinMajority.Sealed.OnBytes.Moves.Making.Octets S β) (u) : (onOracles p).serve ((MoulinMajority.Sealed.OnBytes.Moves.Making.onBytes M.T M.X.K S).link bad M.i) u = (·, u) <$> p := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
  obtain ⟨b, l⟩ := b
  have st (o cx) : MoulinMajority.Sessions.Still ((((d.step M.i (MoulinMajority.Sealed.OnBytes.Moves.Making.wire S) o).via (MoulinMajority.Sealed.OnBytes.Moves.Wish.real M.i M.spare M.hedge)).serve (MoulinMajority.Sealed.OnBytes.Moves.RealKem.Purse.use M.X.K M.i) b).serve (M.T.serve b.pk cx) l) :=
    Keys.still_serve (Keys.still_serve ((Moves.quiet_desk ..).via (Moves.quiet_real _ _ _)) (Moves.quiet_use _ _) _) (Moves.quiet_noting M.T _ _) _
  have so (cx) : MoulinMajority.Sessions.Still (x.elim (pure ∘ .inl) fun y => (Sum.inr <$> MoulinMajority.Sealed.OnBytes.Moves.Making.order b.pk cx M.i (d.named.map fun y => (y.1, y.2.1)) y :
      MoulinMajority.Sealed.OnBytes.Moves.Making.Octets S (Command (MoulinMajority.Sessions.types S Unit) ⊕ MoulinMajority.Sealed.OnBytes.Moves.Order S))) := by
    cases x
    exacts [.ret _, (Moves.quiet_order ..).map _]
  have sc : MoulinMajority.Sessions.Still (M.T.cohorts b.pk) := (MoulinMajority.Sessions.Still.each (α := Dig) fun j => by
    exact Moves.quiet_fn (MoulinMajority.Sealed.OnBytes.hashIn "cohort" [M.T.bytes b.pk (S.committee j)])).map _
  refine (congrArg _ (plain _ _)).trans ((Hop.fixed_eval _ (MoulinMajority.Sessions.Still.map _ (sc.bind fun cx => (so cx).bind fun o => (st o cx).map _)).1).trans
    (congrArg PMF.pure ?_))
  obtain ⟨sd, pk, md⟩ := b
  dsimp only at hp
  subst hp
  simp only [Hop.eval_map, Hop.eval_bind]
  rcases x with y | y
  · rfl
  · simp only [Sum.elim_inr, Hop.eval_map]; rfl
theorem Suits.old {T : Site} {K} (h : Suits T G K) : Moves.Suits (old T) (G.static ∅) K :=
  ⟨⟨MoulinMajority.Adaptive.tie_ok.1 h.fit, h.dense⟩, h.context, h.sized, h.valid, h.wide⟩
theorem pure_inj {β : Type} {a b : β} (h : PMF.pure a = PMF.pure b) : a = b := (PMF.mem_support_pure_iff ..).1 (h ▸ (PMF.mem_support_pure_iff ..).2 rfl)

namespace Frame
variable (F : Frame G) (At : List Bytes → Wallet G → sealed.party.KeyGen → Bool → Moves.Held (G.static ∅) → Prop)
  (Mv : List Bytes → Wallet G → sealed.party.Reshare → Bool → Moves.Held (G.static ∅) → Prop)
/-- A key generation holds the hash of its committee. -/
def Home (a : Moves.Held (G.static ∅)) : Prop := ∀ ρ, a.proc.t = .keygen ρ → a.proc.parts.getD 3 [] = F.cx ρ
/-- The seat of the code stands for the process a', through the static machine on the parts of its task. -/
def Sits (b : Purse G) (s : Moves.Seat (G.static ∅)) (a' : MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Seat G) : Prop := ∃ (a : Moves.Held (G.static ∅)) (l : _), a' = a.up (F.whole a.proc.parts) ∧ Fills (F.whole a.proc.parts) G F.cx l ∧ F.Home a ∧
  (F.machine a.proc.parts).Seated (wallet b l) (At a.proc.parts) (Mv a.proc.parts) s a
structure Stands (d : Bench G) (m : Store G × Desk G) : Prop where
  (keys : m.1.1 = (F.spare, F.hedge)) (seed : m.1.2.seed = F.seeds F.i) (pk : m.1.2.pk = F.pk) (armed : m.2.armed = d.armed.map upRequest)
  (shares : List.Forall₂ (F.Kept m.1.2) d.shares m.2.named) (procs : ∀ p, Option.Rel (F.Sits At Mv m.1.2) (d.procs p) (m.2.procs p))
variable {F At Mv} (l₁ : ∀ parts, Lasts (At parts)) (l₂ : ∀ parts, Lasts (Mv parts))
include l₁ l₂
theorem seated_lasts {parts w w' s a} (g : Grows w w') (h : (F.machine parts).Seated w (At parts) (Mv parts) s a) : (F.machine parts).Seated w' (At parts) (Mv parts) s a := by
  have m : (F.machine parts).Mirrors w (At parts) (Mv parts) { procs := fun _ => some s } { procs := fun _ => some a } := ⟨rfl, .nil, fun _ => .some h⟩
  have := (m.lasts wishes (l₁ _) (l₂ _) g).procs 0
  cases this; assumption
theorem Sits.lasts {b b' : Purse G} (e : b'.seed = b.seed) (g : b.made <+: b'.made) {s a} (h : F.Sits At Mv b s a) : F.Sits At Mv b' s a :=
  let ⟨a, l, u, v, w, z⟩ := h; ⟨a, l, u, v, w, seated_lasts l₁ l₂ (w := wallet b l) ⟨e, g, List.prefix_rfl⟩ z⟩
omit l₁ l₂
theorem named_at {a : Moves.Held (G.static ∅)} (h : F.Home a) : Same.Named (F.whole a.proc.parts) F.o F.pk F.cx a.proc.parts a.proc.t := by
  rcases e : a.proc.t with ρ | _ | ⟨S, key, ρ⟩
  · exact (F.name_home ..).trans (by rw [h ρ e]; rfl)
  · trivial
  · refine ⟨Hop.eval F.o (valueMore F.pk F.cx (.context a.proc.parts key.committee ρ)), Hop.fixed_eval _ ?_, ?_⟩
    · rw [valueMore]
      · cases further F.pk F.cx (.context a.proc.parts key.committee ρ : More G) <;> exact fun _ => trivial
      all_goals nofun
    · have n : ((List.ofFn (Hop.eval F.o (valueMore F.pk F.cx (.context a.proc.parts key.committee ρ)) : Dig)).drop 2).length = 62 := by rw [List.length_drop, List.length_ofFn]
      rw [whole, if_neg (by rw [n]; decide), if_neg fun u => absurd ((congrArg List.length u.1).symm.trans n) (by decide)]
theorem fixed_cx (F : Frame G) : fixed F.o (F.T.cohorts F.pk) = .pure F.cx :=
  Hop.fixed_eval _ ((MoulinMajority.Sessions.Still.each (α := Dig) (f := fun j => fn (MoulinMajority.Adaptive.Sealed.OnBytes.hashIn "cohort" [F.T.bytes F.pk (G.committee j)])) fun j => ⟨fun _ => trivial⟩).map _).1
/-- The process at p, on the static side. -/
theorem Stands.seat {d m} (h : F.Stands At Mv d m) (p : ℕ) (x : Given G) : ∃ parts l, ∃ o : Option (Moves.Held (G.static ∅)), Fills (F.whole parts) G F.cx l ∧ m.2.procs p = o.map (·.up (F.whole parts)) ∧
    Option.Rel ((F.machine parts).Seated (wallet m.1.2 l) (At parts) (Mv parts)) (d.procs p) o ∧ (∀ a ∈ o, a.proc.parts = parts ∧ F.Home a) ∧ (o = none → parts = partsOf x) := by
  have := h.procs p
  generalize d.procs p = s at this; generalize m.2.procs p = a at this
  rcases this with ⟨a, l, rfl, v, w, z⟩ | _
  · exact ⟨_, l, some a, v, rfl, .some z, fun _ e => by cases e; exact ⟨rfl, w⟩, nofun⟩
  · exact ⟨_, [], none, F.fills_nil _, rfl, .none, nofun, fun _ => rfl⟩
include l₁ l₂
theorem Stands.placed (same : SameStep) (al : AlonePart) (st : StartPart) (still : StillPart) (hS : Suits F.T G F.X.K)
    (hO : ∀ parts, ∀ k ∈ [0, 1, 3], (F.machine parts).Opens (At parts) (Mv parts) k) (hF : ∀ parts, ∀ k ∈ [0, 1, 3], (F.machine parts).Feeds (At parts) (Mv parts) k)
    {d m x p} (h : F.Stands At Mv d m) (short : Short x) (pl : place x = some p) (one : Once (F.next x m).2.1.2) :
    ∃ d', coded F.T F.X F.i F.first d x = some ((F.next x m).1, d') ∧ F.Stands At Mv d' (F.next x m).2 := by
  obtain ⟨parts, l, o, fl, eo, so, ho, no⟩ := h.seat p x
  obtain ⟨⟨k, b⟩, m⟩ := m
  obtain ⟨keys, seed, pk, armed, shares, procs⟩ := h
  dsimp only at keys seed pk armed shares procs eo so
  subst keys
  let ν := F.whole parts; let M := F.machine parts
  let D : MoulinMajority.Sealed.OnBytes.Moves.Desk (G.static ∅) := ⟨d.armed, m.named.map downNamed, fun q => if q = p then o else none⟩
  let w := wallet b (l ++ wholes m.named)
  have fw : Fills ν G F.cx w.tops := fills_wholes fl _
  have mir : M.Mirrors w (At parts) (Mv parts) (alone d p) D := by
    refine ⟨rfl, List.forall₂_map_right_iff.2 ?_, fun q => ?_⟩
    · have (n : List (Bytes × Record G)) (sub : ∀ y ∈ n, y ∈ m.named) (c) (u : List.Forall₂ (F.Kept b) c n) : List.Forall₂ (fun x y => M.Holds w x (downNamed y)) c n := by
        induction u with
        | nil => exact .nil
        | cons u _ ih => exact .cons (u _ _ fw (covers_wholes _ (sub _ (List.mem_cons_self ..)))) (ih fun y e => sub y (List.mem_cons_of_mem _ e))
      exact this _ (fun _ => id) _ shares
    · by_cases e : q = p
      · simp only [alone, D, if_pos e]
        generalize d.procs p = s at so
        cases so
        exacts [.some (seated_lasts l₁ l₂ (w := wallet b l) ⟨rfl, List.prefix_rfl, List.prefix_append ..⟩ ‹_›), .none]
      · simp only [alone, D, if_neg e]; exact .none
  have up : D.up ν = apart m p := by
    simp only [MoulinMajority.Sealed.OnBytes.Moves.Desk.up, D, apart, armed, List.map_map]
    congr 1
    · exact (List.map_congr_left fun y _ => by simp only [comp, downNamed, upRecord, ν, F.up_downRing]; rfl).trans (List.map_id _)
    · funext q; split_ifs; exacts [eo.symm, rfl]
  obtain ⟨y, s', e₀, e₁, -, fl', keeps⟩ := same G ∅ F.T (fun _ => 0) F.X.K ν F.o F.cx F.i 0 x (fun _ => False) (fun _ => False) F.pk F.pk
    ((((F.spare, F.hedge), D), w.toPurse), w.tops) (by rw [show w.pk = F.pk from pk]; exact F.fixed_cx) fw fun q a e => by
      have e' : a ∈ o := by simp only [D] at e; split_ifs at e; exacts [e, nomatch e]
      obtain ⟨rfl, v⟩ := ho a e'
      rw [show w.pk = F.pk from pk]; exact named_at v
  have e₂ := static_fixed M w pk D 0 x (fun _ => False) F.pk
  rw [F.octet_eq] at e₂
  have e₃ := pure_inj (e₀.symm.trans e₂)
  have e₄ := (still G F.T F.X.K F.o F.i (upBidden x) (((F.spare, F.hedge), b), apart m p)).1 0 (fun _ => False) F.pk
  rw [show upState ν ((((F.spare, F.hedge), D), w.toPurse), w.tops) = (((F.spare, F.hedge), b), apart m p) from congrArg (Prod.mk _) up] at e₁
  have e₅ := pure_inj (e₄.symm.trans e₁)
  have start := fun u => st G M w D x p hS.old pl u
  have grows := (wishes _ M w).2.1 _ (D.step M.i (MoulinMajority.Sealed.OnBytes.Moves.Making.wire _) (M.ordered D x))
  have mirrors := Moves.Machine.step_mirrors wishes (l₁ parts) (l₂ parts) (hO parts) (hF parts) (b := w) ⟨seed, pk⟩ mir x short
  have alone' := (al G x p pl).2 F.T F.X.K F.o F.i ((F.spare, F.hedge), b) m
  dsimp only at mirrors alone'
  rw [show x.map id (M.order D) = M.ordered D x from rfl] at start
  generalize M.runs w (D.step M.i (MoulinMajority.Sealed.OnBytes.Moves.Making.wire _) (M.ordered D x)) = z at e₃ start grows mirrors
  generalize stepAt F.T F.X.K F.o F.i (upBidden x) (((F.spare, F.hedge), b), apart m p) = z' at e₅ alone'
  obtain ⟨⟨y₀, D'⟩, ⟨b', l'⟩⟩ := z
  obtain ⟨y', m'⟩ := z'
  cases e₃; cases e₅
  rw [show F.next x (((F.spare, F.hedge), b), m) = _ from alone'] at one ⊢
  obtain ⟨v, ev, rfl, mir'⟩ := mirrors ⟨one, fun a ha c hc e => List.append_cancel_right ((fl'.2 a ha).symm.trans (by rw [e]; exact fl'.2 c hc))⟩
  refine ⟨graft d p v.2, ?_, rfl, grows.2.1.trans seed, grows.1.trans pk, congrArg (List.map upRequest) mir'.armed.symm, ?_, fun q => ?_⟩
  · rw [coded, (al G x p pl).1]
    exact congrArg (fun u => Option.map _ (Option.map _ u)) ev
  · exact List.forall₂_map_right_iff.2 (mir'.shares.imp fun _ _ u => kept_of (b := upPurse b') fl' u)
  by_cases e : q = p
  swap
  · simp only [graft, joined', update_of_ne e]
    have := procs q
    generalize d.procs q = s at this; generalize m.procs q = a at this
    cases this
    exacts [.some (Sits.lasts l₁ l₂ grows.2.1 grows.2.2.1 ‹_›), .none]
  subst e
  simp only [graft, joined', update_self, upState, MoulinMajority.Sealed.OnBytes.Moves.Desk.up]
  have u := mir'.procs q
  have fact : ∀ a ∈ D'.procs q, a.proc.parts = parts ∧ F.Home a := fun a ha => by
    rcases o with _ | c
    · obtain ⟨u, v⟩ := start (if_pos rfl) a ha
      exact ⟨u.trans (no rfl).symm, fun ρ e => (v ρ e).trans (congrFun (F.cx_eq parts) ρ)⟩
    · obtain ⟨a', ha', t, r⟩ := keeps q c (if_pos rfl)
      obtain rfl : a' = a := Option.some.inj (ha'.symm.trans ha)
      exact ⟨r.trans (ho c rfl).1, fun ρ e => r ▸ (ho c rfl).2 ρ (t ▸ e)⟩
  generalize v.2.procs q = s at u; generalize D'.procs q = a at u fact
  rcases u with @⟨s, a, u⟩ | _
  · obtain ⟨rfl, home⟩ := fact a rfl
    exact .some ⟨a, l', rfl, fl', home, u⟩
  · exact .none
omit l₁ l₂
theorem next_copy (F : Frame G) (p p') (m : Store G × Desk G) : F.next (.inr (.copy p p')) m = ({}, m.1, if m.2.procs p' = none then { m.2 with procs := update m.2.procs p' (m.2.procs p) } else m.2) := by
  have plain {β : Type} (q : Octets G β) (u) : Hop.eval F.o ((onOracles q).serve ((onBytes F.T F.X.K G).link (fun _ => False) F.i) u) = (Hop.eval F.o q, u) := by
    induction q with
    | ret a => rfl
    | draw q k ih => exact ih _
    | ask z k ih => exact ih _
  refine (congrArg (fun r : ((Said G × List (Note (types G Unit))) × Store G × Desk G) × (Party G → Bytes) => (r.1.1.1, r.1.2)) (plain _ _)).trans ?_
  rw [Hop.eval_bind]; rfl
theorem Stands.copied {d m} (h : F.Stands At Mv d m) (p p') :
    ∃ d', coded F.T F.X F.i F.first d (.inr (.copy p p')) = some ((F.next (.inr (.copy p p')) m).1, d') ∧ F.Stands At Mv d' (F.next (.inr (.copy p p')) m).2 := by
  rw [next_copy]
  refine ⟨_, rfl, ?_⟩
  have := h.procs p'
  by_cases c : d.procs p' = none
  · rw [c] at this
    rw [if_pos c, if_pos (by generalize m.2.procs p' = o at this; cases this; rfl)]
    refine ⟨h.keys, h.seed, h.pk, h.armed, h.shares, fun q => ?_⟩
    by_cases e : q = p'
    · subst e; simpa only [update_self] using h.procs p
    · simpa only [update_of_ne e] using h.procs q
  · rw [if_neg c, if_neg fun e => by rw [e] at this; generalize d.procs p' = o at this c; cases this; exact c rfl]
    exact h
theorem fixed_key (F : Frame G) (b : Purse G) (j h) :
    fixed F.o (Prod.fst <$> ((keyOf F.i F.spare j h).serve (Purse.use (gear F.X.K G) F.i) b).via (F.T.oracle (fun _ => []) fun _ => [])) = .pure (F.keyAt b j h) := by
  cases h <;> rfl
theorem Stands.holds {d m} (h : F.Stands At Mv d m) : Holds F.T F.X F.e F.i d m := by
  have all : List.Forall₂ (fun x y => (F.machine []).Holds (wallet m.1.2 (wholes [y])) x (downNamed y)) d.shares m.2.named :=
    h.shares.imp fun x y u => u [] _ (fills_wholes (F.fills_nil []) [y]) (covers_wholes [] (List.mem_singleton_self y))
  refine ⟨h.armed, ?a, all.imp fun x y u => ⟨fun j => F.keyAt m.1.2 j (y.2.2.2 j), ?b, fun j => ?c⟩, fun p => ?d⟩
  case a =>
    rw [kept, recorded]
    generalize d.shares = l at all; generalize m.2.named = l' at all
    induction all with
    | nil => rfl
    | cons u _ ih => exact congrArg₂ _ (Prod.ext u.named.symm (Prod.ext (congrArg MoulinMajority.KeyInfo.up u.key.symm) u.points)) ih
  case b =>
    have k (j) : (F.machine []).keyAt (wallet m.1.2 (wholes [y])) j (downRing y.2.2.2 j) = F.keyAt m.1.2 j (y.2.2.2 j) :=
      (key_at (fills_wholes (F.fills_nil []) [y]) ..).trans (congrArg (fun κ : Ring G => F.keyAt m.1.2 j (κ j)) (F.up_downRing [] _))
    rw [u.share.keys, ← u.share.home]
    exact Eq.trans rfl (congrArg (keyRow (G.committee F.i) F.i) (funext k))
  case c => rw [h.keys]; exact F.fixed_key ..
  case d =>
    have := h.procs p
    generalize d.procs p = s at this; generalize m.2.procs p = a at this
    rcases this with @⟨s, _, a, l, rfl, -, -, u⟩ | _
    swap; · exact .none
    refine .some ?_
    rw [show (a.up (F.whole a.proc.parts)).proc = a.proc.up from rfl, MoulinMajority.Adaptive.Sealed.OnBytes.up_depth]
    cases s with
    | making => exact ⟨u.2.1, u.2.2.1, nofun⟩
    | moving => exact ⟨u.2.1, u.2.2.1, nofun⟩
    | «using» e kept =>
      obtain ⟨t, rid, age, s⟩ := e
      rcases u with ⟨v, u⟩ | ⟨_, _, _, _, -, -, -, -, u, -⟩ <;> refine ⟨u.2.1, u.2.2.1, fun c => ?_⟩ <;> cases s <;> first | exact u.2.2.2 | cases c
end Frame
theorem stepPart_of (same : SameStep) (al : AlonePart) (st : StartPart) (still : StillPart) : StepPart := fun G F hS => by
  choose At l₁ h₁ using fun parts => Moves.making_holds _ (F.machine parts) hS.old
  choose Mv l₂ h₃ using fun parts => Moves.moving_holds _ (F.machine parts) hS.old
  have all (parts) (k) (m : k ∈ [0, 1, 3]) : (F.machine parts).Opens (At parts) (Mv parts) k ∧ (F.machine parts).Feeds (At parts) (Mv parts) k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [Moves.using_holds _ _ hS.old _ _ (l₁ _) (l₂ _), h₁ _ _ (l₂ _), h₃ _ _ (l₁ _)]
  refine ⟨F.Stands At Mv, ⟨rfl, rfl, rfl, rfl, .nil, fun _ => .none⟩, fun _ _ h => h.holds, fun d m x h short one => ?_⟩
  rcases pl : place x with _ | p
  · rcases x with _ | _ | ⟨p, p'⟩ | _ | _ <;> try cases pl
    exact h.copied p p'
  · exact h.placed l₁ l₂ same al st still hS (fun u k m => (all u k m).1) (fun u k m => (all u k m).2) short pl one
end Refine.MoulinSealedBound.AdaptiveMoves
