import Cost.Witness.RangeSeedRun
import Cost.Witness.RangeLists
import Cost.Proof.Range.ListPlan
import RangeKeys.Witness.HashedRun
/-! # A run of range keys with lists and digests within the caps that reaches seeds and a vouch -/
noncomputable section
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
namespace Cost.Range.Lists.Witness
open Classical Common RangeKeys RangeKeys.Progress RangeKeys.Witness Val Finset Function
open ShortLived (rows Row)
open RangeKeys.Hashed (Book Start)
open RangeKeys.Hashed.Play (Actor odds)
open Range.Witness (gather decoded runs_split sem_gather decoded_eq calls_gather calls_asks)
open Data (code)
variable {G : Setting} {B : Book G} {X : Full.Dealing G}

section
variable (κ : Fin G.U) (d : Deal G) {r : ℕ} (P : Fin (r + 1) ↪ Party G) (K : Fin G.D ↪ Party G)
/-- The rounds of key generation after the dealings. They end with the key, which is read off the bodies and `D` calls of `G`. -/
def rounds (body : Party G × Lot G → Dig × Cover G) : Player G (Vec 6 Fq) := do
  let hs := G.Cᶜ.toList
  let π : Plan G := ⟨{ d with counted := G.Cᶜ, cm := fun j b => (body (j, b)).1 }, r, P, K, ∑ j, (body (K j, d.key (K j))).2.1⟩
  asks κ ((hs ×ˢ hs).map fun x => ⟨x.1, .take x.2, ()⟩)
  let _ ← gather κ (.echoDeal π.deal) hs; let _ ← gather κ .spares hs; let _ ← gather κ (.echoPlan π) hs
  let ko ← gather κ .openKey hs; let _ ← gather κ (.vouch (decoded ko) []) hs
  let o : Fin G.D → Dig × Cover G ← each G.D fun i => call (Move.commit (κ, π.place none i) (decoded ko i))
  pure (π.sum - (∑ i, (o i).2).1)
/-- Key generation on the lots that `d` names, with all honest dealers counted. -/
def keying : Player G (Vec 6 Fq) := gather κ .deal G.Cᶜ.toList >>= fun u => rounds κ d P K fun e => (u e.1).elim 0 (·.1 e.2)
end
/-- Its moves, sent as turns in the session `κ` with the corrupt places `S`. -/
def desk (κ : Fin G.U) (S : Finset (Party G)) : (x : Move (B.inner κ S).on) → Actor B X x.Reply
  | .hash y => call (R := Hashed.Move.Reply) (.hash y) | .commit e op => call (R := Hashed.Move.Reply (B := B) (X := X)) (.commit e op)
  | .ask _ l x => Option.join <$> Hashed.Play.turn κ S l x | .sign .. => pure none
/-- It opens the session `x`, computes its name, makes a key, and asks for the seeds and the vouch of place `l`. The terms of its output are one byte if the
request for seeds is answered. -/
def visitor (x : Start B) (key : Party G → Lot G) (kept : Party G → ℕ → Lot G) {r : ℕ} (P : Fin (r + 1) ↪ Party G) (K : Fin G.D ↪ Party G) (σ : G.Γ.Sig) (l : Party G) :
    Hashed.Adversary B X := fun i => do
  let κ ← call (Hashed.Move.open x) >>= fun _ => Hashed.Play.nameOf x
  let t ← (keying (G := (B.inner κ x.1.bad).on) κ ⟨∅, 0, key, kept⟩ P K).via (desk κ x.1.bad)
  let y : Option (Option _) ← call (Hashed.Move.turn κ x.1.bad (.seeds l)); let _ ← call (Hashed.Move.vouch κ l (.of i.1 t))
  pure ⟨x.1, if y.join ≠ none then [1] else [], .of i.1 t, K, fun _ => σ, [], []⟩
/-- Three identities, lists of four places, three lots and one opened session. The list leaves the last place corrupt. -/
abbrev hall (r : Row) (L k : ℕ) : Pool := ⟨Seeds.Witness.wider r L, 3, 1, k⟩
def seats (r : Row) (L k : ℕ) : Start (hall r L k).B := ((fun i => if h : i.val < 3 then some ⟨i, h⟩ else none, []), [], [])
def guest (r : Row) (L k : ℕ) : Hashed.Adversary (hall r L k).B (hall r L k).X :=
  visitor (r := 2) (seats r L k) (fun _ => (0 : Fin 3)) (fun _ _ => (1 : Fin 3)) (Fin.castLEEmb (by decide : 3 ≤ 4)) (Seeds.Witness.makers r L) Nilas.Witness.blank (0 : Fin 4)
/-- At each row this adversary meets the caps with 30 moves, one of them for seeds, and the rules with four queries. With certainty the session is opened
on a list with one corrupt place, the request for seeds is answered under a deal in which lot 2 of each honest dealer is spare, and the identity at place 0
is asked to sign the vouch for the key of the output. The run ends there: no request is held or answered in it (`Range.Witness.Reached` in
lean/Cost/Witness/RangeRun.lean has these rounds in the base game). -/
def Reached : Prop := ∀ r ∈ rows, ∀ L < 2 ^ 16, ∀ k ≤ 16, let x := seats r L k
  (hall r L k).Ok ∧ x.1.bad = ({3} : Finset (Fin 4)) ∧ Capped (guest r L k) ⟨⟨30, 2 ^ 31, 0, 2 ^ 20⟩, 1⟩ ∧ (Rules.counted 4).Bounds Hashed.Move.isHash (guest r L k) ∧
  odds Hashed.passes (fun _ e => e.f.terms = [1] ∧ ∃ κ, e.s.opened κ = some x ∧ (∃ v ∈ e.s.signed, v.origin = some (κ, (0 : Fin 4)) ∧ v.pk = e.f.pk) ∧
    ∃ d, (e.s.steps ((hall r L k).B.inner κ x.1.bad)).1.HoldsDeal κ (0 : Fin 4) d ∧ ∀ i ∉ x.1.bad, d.Spare i (2 : Fin 3)) (guest r L k) = 1

section
variable {κ : Fin G.U} {g : Oracles G} {a : Rho × Mat} {sk : Party G → G.Γ.SK}
theorem sem_commits {n : ℕ} (e : Fin n → Label G) (op : Fin n → RangeKeys.Op) (s) : Progress.sem (host a) sk g a.2 (each n fun i => (call (Move.commit (e i) (op i)) : Player G (Dig × Cover G))) s =
    .pure (fun i => commitAt g (e i) (op i), s) := by
  induction n with
  | zero => exact congrArg (fun u => PMF.pure (u, s)) (funext fun i => i.elim0)
  | succ n ih =>
    rw [each, sem_then (x := commitAt g (e 0) (op 0)) (s' := s) rfl, sem_then (ih _ _)]
    exact congrArg (fun u => PMF.pure (u, s)) (funext fun i => by cases i using Fin.cases <;> rfl)
theorem keyed {E w} (hG : G.Fit E w) {d : Deal G} {r : ℕ} {P : Fin (r + 1) ↪ Party G} {K : Fin G.D ↪ Party G}
    (hd : ∀ i, (d.key i).val < G.ks ∧ (∀ n, G.ks ≤ (d.kept i n).val) ∧ Set.InjOn (d.kept i) (Set.Iio G.ny)) (hP : ∀ i, P i ∉ G.C) (hK : ∀ i, K i ∈ Set.range P) :
    ∃ t s cm, Progress.sem (host a) sk g a.2 (keying κ d P K) .empty = .pure (t, s) ∧
      ∀ l ∉ G.C, s.HoldsDeal κ l { d with counted := G.Cᶜ, cm := cm } ∧ (l, G.str (PK.of a t) []) ∈ s.vouched := by
  let body (e : Party G × Lot G) : Dig × Cover G := if e.1 ∈ G.C then 0 else Progress.cover g a κ e
  let π : Plan G := ⟨{ d with counted := G.Cᶜ, cm := fun j b => (body (j, b)).1 }, r, P, K, ∑ j, (body (K j, d.key (K j))).2.1⟩
  have good (i) : (π.place none i).1 ∉ G.C := by obtain ⟨j, e⟩ := hK i; exact (show K i ∉ G.C from e ▸ hP j)
  have at' (i) : body (π.place none i) = Progress.cover g a κ (π.place none i) := if_neg (good i)
  have hsum : π.sum = ∑ i, (Progress.cover g a κ (π.place none i)).2.1 := by
    show ∑ j, (body (K j, d.key (K j))).2.1 = _; exact sum_congr rfl fun i _ => by rw [← at' i]; rfl
  obtain ⟨dealt, spare, ko, s₁, r₁, true₁, y₁, -, -, fresh⟩ := makesKey G E w hG g a κ π [] ⟨⟨fun i => mem_compl.2 (hP i), hK⟩, ⟨by
    have := hG.card_le; have := hG.three
    show G.f + 1 ≤ #G.Cᶜ; rw [card_compl, Fintype.card_fin]; omega, hd⟩, fun i => congrArg Prod.fst (at' i)⟩ (fun i _ hi b => congrArg Prod.fst (if_neg hi)) hsum
  have mine (l i) : theirs g κ π none l i = 0 := if_neg (good i)
  simp only [mine, Prod.fst_zero, add_zero] at y₁
  obtain ⟨_, r₁, p₇⟩ := runs_split r₁; obtain ⟨_, r₁, p₆⟩ := runs_split r₁; obtain ⟨_, r₁, p₅⟩ := runs_split r₁; obtain ⟨_, r₁, p₄⟩ := runs_split r₁
  obtain ⟨_, r₁, p₃⟩ := runs_split r₁; obtain ⟨_, p₁, p₂⟩ := runs_split r₁
  have held (j) (hj : j ∉ G.C) : (s₁.proc κ j).deal = some π.deal := ((runs_le p₇).proc _ _).deal _ <| ((runs_le p₆).proc _ _).deal _ <| ((runs_le p₅).proc _ _).deal _ <|
    ((runs_le p₄).proc _ _).deal _ <| Seeds.Witness.runs_each (T := fun l s => (s.proc κ l).deal = some π.deal) (fun _ _ _ h => (h.proc _ _).deal _) (fun j s => by
      rw [act]; split_ifs
      exacts [fun _ => by simp [State.put], fun h => absurd rfl h]) _ p₃ j (mem_toList.2 (mem_compl.2 hj))
  replace p₂ := (List.map_congr_left (f := Progress.taking π.deal) (g := fun x => (⟨x.1, .take x.2, ()⟩ : Turn G)) (l := G.Cᶜ.toList ×ˢ G.Cᶜ.toList) fun x hx =>
    if_neg (mem_compl.1 (mem_toList.1 (List.mem_product.1 hx).2))) ▸ p₂
  have seen : (fun e : Party G × Lot G => ((if e.1 ∈ G.Cᶜ.toList then some (dealt e.1) else none).elim 0 (·.1 e.2) : Dig × Cover G)) = body :=
    funext fun e => by by_cases c : e.1 ∈ G.C <;> simp [body, c, true₁]
  have key : π.sum - (∑ i, (commitAt g (κ, π.place none i) (openings g κ π none i)).2).1 = image a.2 (RangeKeys.Witness.total g κ π none) := by
    rw [hsum, RangeKeys.Witness.total, image_sum, Prod.fst_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : (π.place none i).2.val < G.ks := (hd _).1
    simp only [Progress.cover, content, if_pos this, Prod.fst_add]
    exact add_sub_cancel_right _ _
  refine ⟨_, s₁, _, ?_, fun l hl => ⟨⟨held l hl, quorum_all held⟩, (fresh l hl).1⟩⟩
  rw [keying, sem_then (sem_gather _ p₁)]
  refine (congrArg (fun x => Progress.sem _ _ g a.2 (rounds κ d P K x) _) seen).trans ?_
  rw [rounds, sem_then (sem_asks (ok := fun _ => True) (fun _ _ _ _ => rfl) p₂ fun _ _ => trivial), sem_then (sem_gather _ p₃), sem_then (sem_gather _ p₄),
    sem_then (sem_gather _ p₅), sem_then (sem_gather _ p₆), decoded_eq y₁, sem_then (sem_gather _ p₇), sem_then (sem_commits ..), ← key]
  rfl
/-- The requests that key generation sends. -/
def Sent (d : Deal G) : Ask G → Prop
  | .deal | .take _ | .spares | .openKey => True | .echoDeal d' => d'.kept = d.kept | .echoPlan π => π.deal.kept = d.kept | .vouch _ y => y = [] | _ => False
theorem calls_keying {o : Move G → Bool} {n m : ℕ} {d : Deal G} {r} {P : Fin (r + 1) ↪ Party G} {K} (h : ∀ l x, Sent d x → (o (.ask κ l x)).toNat ≤ n)
    (h' : ∀ e op, (o (.commit e op)).toNat ≤ m) : (keying κ d P K).Calls o ((6 * #G.Cᶜ + #G.Cᶜ * #G.Cᶜ) * n + G.D * m) := by
  have one {x : Ask G} (e : Sent d x) := length_toList G.Cᶜ ▸ calls_gather (fun l => h l x e) G.Cᶜ.toList
  have two := calls_asks (κ := κ) (o := o) (n := n) ((G.Cᶜ.toList ×ˢ G.Cᶜ.toList).map fun x => ⟨x.1, .take x.2, ()⟩) fun t ht => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ht
    exact h _ _ trivial
  rw [List.length_map, List.length_product, length_toList] at two
  have three (e : Fin G.D → Label G) (op : Fin G.D → RangeKeys.Op) : (each G.D fun i => (call (Move.commit (e i) (op i)) : Player G (Dig × Cover G))).Calls o (G.D * m) :=
    Prog.Calls.each fun _ => (Prog.Calls.call _).mono (h' _ _)
  refine ((one (by exact trivial)).bind fun _ => two.bind fun _ => (one (by exact rfl)).bind fun _ => (one (by exact trivial)).bind fun _ => (one (by exact rfl)).bind fun _ =>
    (one (by exact trivial)).bind fun _ => (one (by exact rfl)).bind fun _ => (three _ _).bind fun _ => Prog.Calls.pure _ 0).mono (le_of_eq (by ring))
end
variable {κ : Fin G.U} {S : Finset (Party G)} {α : Type}
/-- The move that stands for a move below, and the moves that the desk does not carry. -/
def upper (κ : Fin G.U) (S : Finset (Party G)) : Move (B.inner κ S).on → Hashed.Move B X
  | .hash y => .hash y | .commit e op => .commit e op | .ask _ l x => .turn κ S (.ask l x) | .sign .. => .hash []
def astray (κ : Fin G.U) : Move G → Bool | .ask κ' .. => κ' ≠ κ | .sign .. => true | _ => false
theorem calls_desk {o : Hashed.Move B X → Bool} : ∀ {p : Player (B.inner κ S).on α} {n}, p.Calls (fun y => o (upper κ S y)) n → (p.via (desk κ S)).Calls o n := fun {p} => by
  induction p with
  | ret => exact fun _ => trivial
  | draw _ _ ih => exact fun u b => ih b (u b)
  | ask x _ ih =>
    cases x with
    | sign => exact fun u => (ih _ (u.2 none)).mono (Nat.sub_le ..)
    | _ => exact fun u => ⟨u.1, fun y => ih _ (u.2 _)⟩
open Hashed.Play in
theorem lifted {g : Functions B X} {a sk} {p : Player (B.inner κ S).on α} : p.Calls (astray (G := (B.inner κ S).on) κ) 0 → ∀ s : Hashed.State B, (s.opened κ).map (·.1.bad) = some S →
    ∀ r ∈ (sem g (Hashed.host a) sk (p.via (desk κ S)) s).support, r.2.opened = s.opened ∧
      (r.1, (r.2.steps (B.inner κ S)).1) ∈ (Progress.sem (host a) (fun _ => ()) (RangeKeys.Lists.seen (lotsAt g) (B.inner κ S)) a.2 p (s.steps (B.inner κ S)).1).support := by
  induction p with
  | ret v => intro _ s _ r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨rfl, (PMF.mem_support_pure_iff _ _).2 rfl⟩
  | draw l k ih =>
    intro u s o r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact (ih b (u b) s o r hr).imp_right fun v => (PMF.mem_support_bind_iff ..).2 ⟨b, hb, v⟩
  | ask x k ih =>
    intro u s o r hr
    cases x with
    | hash y => exact ih _ (u.2 _) s o r hr
    | commit e op => exact ih _ (u.2 _) s o r hr
    | sign => exact absurd u.1 (by simp [astray])
    | ask κ' l x =>
      obtain rfl : κ = κ' := Eq.symm (by simpa [astray] using u.1)
      replace hr : r ∈ (sem g (Hashed.host a) sk (turn κ S l x >>= fun y => (k y.join).via (desk κ S)) s).support := hr
      rw [Hashed.Play.sem_bind, Hashed.Play.sem, turn, Common.serve_call, Hashed.host, if_pos o, Common.via_map, Hop.fixed_map, fixed_lots, Full.host, Common.via_map, Hop.fixed_map,
        RangeKeys.Lists.Run.fixed_seen] at hr
      obtain ⟨y₂, h₂, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      obtain ⟨y₁, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₂
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
      have := ih _ (by simpa [astray] using u.2 y.1) _ (by exact o) r hr
      refine ⟨this.1, ?_⟩
      change _ ∈ (Progress.sem _ _ _ _ (call (Move.ask (G := (B.inner κ S).on) κ l x) >>= k) _).support
      rw [Progress.sem_bind, Progress.sem, Common.serve_call]
      exact (PMF.mem_support_bind_iff ..).2 ⟨y, hy, by have t := this.2; simp only [update_self] at t; exact t⟩
section
variable {x : Start B} {key : Party G → Lot G} {kept : Party G → ℕ → Lot G} {r : ℕ} {P : Fin (r + 1) ↪ Party G} {K : Fin G.D ↪ Party G} {σ : G.Γ.Sig} {l : Party G}
open Hashed.Play in
attribute [local irreducible] PK.encode in
theorem visited (h1 : 1 ≤ G.N) (h2 : G.N ≤ 128) (hx : x.1.Sound) (hm : 0 < B.most) (hd : ∀ i, (key i).val < G.ks ∧ (∀ n, G.ks ≤ (kept i n).val) ∧ Set.InjOn (kept i) (Set.Iio G.ny))
    (hP : ∀ i, P i ∉ x.1.bad) (hK : ∀ i, K i ∈ Set.range P) {j} (hl : x.1.1 l = some j) {T : ∀ κ, Deal (B.inner κ x.1.bad).on → Prop}
    (hT : ∀ κ cm, T κ ⟨(B.inner κ x.1.bad).badᶜ, cm, key, kept⟩) : odds Hashed.passes (fun _ e => e.f.terms = [1] ∧ ∃ κ, e.s.opened κ = some x ∧ (∃ v ∈ e.s.signed, v.origin = some (κ, l) ∧ v.pk = e.f.pk) ∧
      ∃ d, (e.s.steps (B.inner κ x.1.bad)).1.HoldsDeal κ l d ∧ T κ d) (visitor (X := X) x key kept P K σ l) = 1 := by
  refine RangeKeys.Lists.Control.sure_of_at _ fun g => RangeKeys.Witness.At.any _ fun a =>
    RangeKeys.Witness.At.bind (at_last fun k _ z hz ok _ => ?_) fun e he => RangeKeys.Witness.At.pure (P := id) he
  let κ := Hashed.Play.nameAt g x
  have bad : (B.inner κ x.1.bad).bad = x.1.bad := Hashed.bad_mark κ _
  have honest : l ∉ (B.inner κ x.1.bad).bad := fun c => by have := (mem_filter.1 (show l ∈ x.1.bad from bad ▸ c)).2; rw [hl] at this; cases this
  obtain ⟨E, hG⟩ := fit_on (B := B) h1 h2 hx.1 κ
  obtain ⟨t, s₁, cm, run, done⟩ := keyed (G := (B.inner κ x.1.bad).on) (κ := κ) (g := RangeKeys.Lists.seen (lotsAt g) (B.inner κ x.1.bad)) (a := a) (sk := fun _ => ()) hG (d := ⟨∅, 0, key, kept⟩) (P := P) (K := K) hd
    (fun i c => hP i (bad ▸ c)) hK
  obtain ⟨s₀, first, o₀, e₀⟩ : ∃ s₀ : Hashed.State B, sem g (Hashed.host a) (fun j => (k j).2) (call (Hashed.Move.open x) >>= fun _ => Hashed.Play.nameOf x : Actor B X _) .empty = .pure (κ, s₀) ∧
      s₀.opened κ = some x ∧ (s₀.steps (B.inner κ x.1.bad)).1 = .empty :=
    ⟨_, Hashed.Play.sem_then (sem_open ..) _, (congrFun (begin_empty hx hm _) _).trans (update_self ..), rfl⟩
  rw [visitor, Hashed.Play.sem_then first, Hashed.Play.sem_bind] at hz
  obtain ⟨u, hu, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨o₁, e₁⟩ := lifted ((calls_keying (n := 0) (m := 0) (fun _ _ _ => by simp [astray]) fun _ _ => le_rfl).mono (by simp)) s₀ (by rw [o₀]; rfl) u hu
  rw [e₀, run] at e₁
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj ((PMF.mem_support_pure_iff _ _).1 e₁)
  replace o₁ : u.2.opened κ = some x := o₁ ▸ o₀
  rw [Hashed.Play.sem_bind] at hz
  obtain ⟨y, hy, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  have seeds : y.1.join ≠ none ∧ y.2.opened = u.2.opened ∧ y.2.steps = u.2.steps := by
    rw [Hashed.Play.sem, Common.serve_call, Hashed.host, if_pos (by rw [o₁]; rfl), Common.via_map, Hop.fixed_map, fixed_lots, Full.host, e₂, (done l honest).1.1] at hy
    simp only [e₂, honest, (done l honest).1, not_false_eq_true, and_self, if_true, Common.via_map, Hop.fixed_map] at hy
    obtain ⟨y₁, h₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨y₀, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 h₁
    exact ⟨nofun, rfl, update_eq_self ..⟩
  rw [Hashed.Play.sem_bind] at hz
  obtain ⟨v, hv, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
  obtain ⟨-, still, signed⟩ := sem_vouch (seeds.2.1 ▸ o₁) hl (by rw [seeds.2.2, e₂, e₁]; exact (done l honest).2) v hv
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
  exact ⟨if_pos seeds.1, κ, by rw [still.1, seeds.2.1, o₁], ⟨_, signed ▸ List.mem_cons_self, rfl, rfl⟩, _, by rw [still.2.1, seeds.2.2, e₂]; exact (done l honest).1, hT κ cm⟩
theorem calls_visitor {o : Hashed.Move B X → Bool} {n m a b c d : ℕ} (h : ∀ κ j (y : Ask (B.inner κ x.1.bad).on), Sent (G := (B.inner κ x.1.bad).on) ⟨∅, 0, key, kept⟩ y → (o (.turn κ x.1.bad (.ask j y))).toNat ≤ n)
    (h' : ∀ e op, (o (.commit e op)).toNat ≤ m) (h₁ : (o (.open x)).toNat ≤ a) (h₂ : ∀ y, (o (.name y)).toNat ≤ b) (h₃ : ∀ κ, (o (.turn κ x.1.bad (.seeds l))).toNat ≤ c)
    (h₄ : ∀ κ (i : Rho × Mat) t, (o (.vouch κ l (.of i t))).toNat ≤ d) (i) :
    (visitor x key kept P K σ l i).Calls o (a + 2 * b + ((6 * #x.1.badᶜ + #x.1.badᶜ * #x.1.badᶜ) * n + G.D * m) + c + d) := by
  have name : (Hashed.Play.nameOf (X := X) x).Calls o (b + b) := ((Prog.Calls.call _).mono (h₂ _)).bind fun _ => ((Prog.Calls.call _).mono (h₂ _)).map
  have make (κ) := (calls_desk (calls_keying (G := (B.inner κ x.1.bad).on) (o := fun y => o (upper κ x.1.bad y)) (κ := κ) (d := ⟨∅, 0, key, kept⟩) (P := P) (K := K) (h κ) h')).mono
    (congrArg (fun S : Finset (Party G) => (6 * #Sᶜ + #Sᶜ * #Sᶜ) * n + G.D * m) (Hashed.bad_mark (B := B) κ x.1.bad)).le
  exact ((((Prog.Calls.call _).mono h₁).bind fun _ => name).bind fun κ => (make κ).bind fun _ => ((Prog.Calls.call _).mono (h₃ κ)).bind fun _ =>
    ((Prog.Calls.call _).mono (h₄ κ _ _)).bind fun _ => Prog.Calls.pure _ 0).mono (by omega)
theorem leaves_visitor (i) : Leaves (fun f => ∃ y t, y.length ≤ 1 ∧ f = ⟨x.1, y, .of i.1 t, K, fun _ => σ, [], []⟩) (visitor (X := X) x key kept P K σ l i) := by
  unfold visitor
  iterate 4 refine Hop.leaves_bind (Hop.leaves_true _) fun _ _ => ?_
  exact ⟨_, _, by split_ifs <;> simp, rfl⟩
end
theorem size_key (a : Rho × Mat) (t : Vec 6 Fq) : (code (PK.of a t)).size ≤ 2 ^ 19 := by
  have d := Ladder.size_mat a.2; have e : (code a.1).size ≤ 258 := Small.out (α := Fin 32 → Fin 256) _
  have f : (code (high t)).size ≤ 20000 := (Small.out (high t)).trans (by decide +kernel)
  change (code a.1).size + ((code a.2).size + (code (high t)).size + 1) + 1 ≤ _; omega
theorem reached : Reached := fun r hr L hL k hk => by
  intro x
  have ok : (hall r L k).Ok := ⟨(Seeds.Witness.reached r hr L hL k hk 0).1, (by decide : 2 ≤ 3), hk, (by decide : 3 ≤ 2 ^ 20), (by decide : 1 ≤ 2 ^ 64)⟩
  have : Lists.Sound (hall r L k) := ⟨ok⟩
  have : Roomy (hall r L k).form := instRoomyFormOfSound (P := hall r L k)
  have D : (hall r L k).G.D = 2 := by simp [Setting.D, Setting.f]
  have bad : x.1.bad = ({3} : Finset (Fin 4)) := (by decide : ({i : Fin 4 | (if h : i.val < 3 then some (⟨i, h⟩ : Fin 3) else none) = none} : Finset _) = {3})
  have three : #x.1.badᶜ = 3 := by rw [bad]; exact (by decide : #({3} : Finset (Fin 4))ᶜ = 3)
  have sound : x.1.Sound := ⟨by rw [bad]; simp [Setting.f], (by decide : ∀ (i j : Fin 4) (y : Fin 3), (if h : i.val < 3 then some (⟨i, h⟩ : Fin 3) else none) = some y →
    (if h : j.val < 3 then some (⟨j, h⟩ : Fin 3) else none) = some y → i = j)⟩
  have list : (code x.1).size ≤ 40 := (by decide +kernel : (code (α := (Fin 4 → Option (Fin 3)) × Bytes) (fun i => if h : i.val < 3 then some ⟨i, h⟩ else none, [])).size ≤ 40)
  have n : (code ([] : Bytes)).size ≤ 2 := by decide +kernel
  refine ⟨ok, bad, ⟨⟨fun i => ?_, fun i => leaves_wider (by rintro _ ⟨_, _, _, rfl⟩; exact le_rfl) (leaves_visitor i)⟩, fun i => ⟨?_, ?_, leaves_wider ?_ (leaves_visitor i)⟩⟩,
    (Common.Hop.rulesMeet _ _ _ _ _).1 _ 4 fun i => ?_, ?_⟩
  · exact ((calls_visitor (n := 1) (m := 0) (a := 1) (b := 0) (c := 1) (d := 1) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) i).mono (by rw [three, D])).law
  · exact ((calls_visitor (n := 0) (m := 0) (a := 0) (b := 0) (c := 1) (d := 0) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) i).mono (by rw [three, D])).law
  · have z {y : Hashed.Move (hall r L k).B (hall r L k).X} (h : (code y).size ≤ 2 ^ 31) (h' : Neat y) : (!y.isHash && decide (2 ^ 31 < (code y).size ∨ ¬ Neat y)).toNat ≤ 0 :=
      (congrArg Bool.toNat (Bool.and_eq_false_iff.2 (.inr (decide_eq_false (not_or.2 ⟨not_lt.2 h, not_not.2 h'⟩))))).le
    have name (κ : Fin (hall r L k).G.U) : (code κ).size ≤ 513 := Nilas.size_nat (k := 512) (κ.isLt.trans_le (by norm_num : 256 ^ 64 ≤ 2 ^ 512))
    have place (j : Fin 4) : (code j).size ≤ 3 := Nilas.size_nat (k := 2) j.isLt
    have turn (κ : Fin (hall r L k).G.U) (v : Val) (h : v.size ≤ 2 ^ 30 + 2 ^ 10) : (pair (num 5) (pair (code κ) (pair (code x.1.bad) v))).size ≤ 2 ^ 31 := by
      have := name κ; have : (code x.1.bad).size ≤ 4 * (2 + 1) + 1 := Nilas.size_fn fun i => Small.out _
      simp only [Val.size, show Nat.size 5 = 3 by decide]; omega
    have ask (j : Fin 4) (m : ℕ) (hm : m < 2 ^ 4) (v : Val) (h : v.size ≤ 2 ^ 30) : (pair (num 0) (pair (code j) (pair (num m) v))).size ≤ 2 ^ 30 + 2 ^ 10 := by
      have := place j; have := Nat.size_le.2 hm
      simp only [Val.size, Nat.size_zero]; omega
    refine ((calls_visitor (o := fun y => !y.isHash && decide (2 ^ 31 < (code y).size ∨ ¬ Neat y)) (n := 0) (m := 0) (a := 0) (b := 0) (c := 0) (d := 0) (fun κ j y h => ?_)
      (fun _ _ => le_rfl) (z (y := .open x) ?_ trivial) (fun _ => le_rfl) (fun κ => z (y := .turn κ x.1.bad (.seeds (0 : Fin 4))) (turn κ (pair (num 2) (code (0 : Fin 4))) (by
        have := place 0; simp only [Val.size, show Nat.size 2 = 2 by decide]; omega)) trivial)
      (fun κ a t => z (y := .vouch κ (0 : Fin 4) (.of a t)) ?_ trivial) i).mono (by rw [three, D])).law
    · cases y with
      | deal => exact z (y := .turn κ _ (.ask j .deal)) (turn κ _ (ask j 0 (by decide) _ (by decide))) trivial
      | take i => exact z (y := .turn κ _ (.ask j (.take i))) (turn κ _ (ask j 1 (by decide) (code i) ((place i).trans (by decide)))) trivial
      | spares => exact z (y := .turn κ _ (.ask j .spares)) (turn κ _ (ask j 4 (by decide) _ (by decide))) trivial
      | openKey => exact z (y := .turn κ _ (.ask j .openKey)) (turn κ _ (ask j 6 (by decide) _ (by decide))) trivial
      | echoDeal d =>
        exact z (y := .turn κ _ (.ask j (.echoDeal d))) (turn κ _ (ask j 3 (by decide) (code d) ((size_deal (V := (hall r L k).at κ x.1.bad) d).trans (Nat.sub_le ..))))
          fun _ _ _ => by rw [show d.kept = _ from h]
      | echoPlan π =>
        exact z (y := .turn κ _ (.ask j (.echoPlan π))) (turn κ _ (ask j 5 (by decide) (code π) (size_plan (V := (hall r L k).at κ x.1.bad) π)))
          fun _ _ _ => by rw [show π.deal.kept = _ from h]
      | vouch ops y =>
        obtain rfl : y = [] := h
        exact z (y := .turn κ _ (.ask j (.vouch ops []))) (turn κ _ (ask j 7 (by decide) (pair (code ops) (code ([] : Bytes)))
          ((Nat.succ_le_succ (Nat.add_le_add (size_ops (F := (hall r L k).form) ops) n)).trans (by decide)))) trivial
      | _ => exact h.elim
    · change Nat.size 4 + 1 + ((code x.1).size + ((code ([] : Bytes)).size + (code ([] : Bytes)).size + 1) + 1) + 1 ≤ _
      rw [show Nat.size 4 = 3 by decide]; omega
    · have := name κ; have := size_key a t
      change Nat.size 6 + 1 + ((code κ).size + (1 + (code (PK.of a t)).size + 1) + 1) + 1 ≤ _
      rw [show Nat.size 6 = 3 by decide]; omega
  · rintro _ ⟨y, t, hy, rfl⟩
    have b := Nilas.Witness.size_sig (s := Nilas.Witness.blank) (Nat.zero_le _); have := size_key i.1 t
    have : (code y).size ≤ 10 := by rw [bytes_size]; omega
    have : (code (Seeds.Witness.makers r L : _ → Fin 4)).size ≤ 9 :=
      (Nilas.size_fn (b := 3) (f := (Seeds.Witness.makers r L : _ → Fin 4)) fun j => Nilas.size_nat (k := 2) (Seeds.Witness.makers r L j).isLt).trans (by rw [show (Seeds.Witness.wider r L).G.D = 2 from D])
    have : (code (fun _ : Fin (hall r L k).G.D => Nilas.Witness.blank)).size ≤ 80003 := (Nilas.size_fn (b := 40000) fun _ => b).trans (by rw [D])
    change (code x.1).size + ((code y).size + ((code (PK.of i.1 t)).size + ((code (Seeds.Witness.makers r L : _ → Fin 4)).size +
      ((code (fun _ : Fin (hall r L k).G.D => Nilas.Witness.blank)).size + ((code ([] : Bytes)).size + 1 + 1) + 1) + 1) + 1) + 1) + 1 ≤ 2 ^ 20
    omega
  · exact ((calls_visitor (n := 0) (m := 1) (a := 0) (b := 1) (c := 0) (d := 0) (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) le_rfl (fun _ => le_rfl) (fun _ => le_rfl)
      (fun _ _ _ => le_rfl) i).mono (by rw [three, D])).law
  · have a₁ (i : Fin 3) : Fin.castLEEmb (by decide : 3 ≤ 4) i ∉ x.1.bad := bad ▸ (by decide : ∀ i : Fin 3, Fin.castLE (by decide : 3 ≤ 4) i ∉ ({3} : Finset (Fin 4))) i
    have a₂ (i : Fin (Seeds.Witness.wider r L).G.D) : Seeds.Witness.makers r L i ∈ Set.range (Fin.castLEEmb (by decide : 3 ≤ 4)) :=
      ⟨⟨i.val, i.isLt.trans_le (D.le.trans (by decide))⟩, rfl⟩
    have a₃ : x.1.1 (0 : Fin 4) = some (0 : Fin 3) := rfl
    unfold guest
    refine visited (G := (hall r L k).G) (x := x) (T := fun _ d => ∀ i ∉ x.1.bad, d.Spare i (2 : Fin 3)) (by decide : 1 ≤ 4) (by decide : 4 ≤ 128) sound Nat.one_pos
      (fun _ => ⟨Nat.one_pos, fun _ => le_rfl, fun a (ha : a < 1) b (hb : b < 1) _ => by omega⟩) a₁ a₂ a₃ fun κ _ i hi => ⟨mem_compl.2 fun c => hi ?_, ?_, fun _ _ => ?_⟩
    exacts [Hashed.bad_mark (B := (hall r L k).B) κ x.1.bad ▸ c, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1)]
end Cost.Range.Lists.Witness
