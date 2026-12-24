import MoulinMajority.Sealed.Identify.Proof.FindSplitCode
import MoulinMajority.Proof.Findings.Empty
import MoulinMajority.Proof.Programs.All
/-! # A clean replay of a failed batch -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Split
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Mac pairOf answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Find (BadOf totalsOf RowEvent residues Made Drawn')
variable {t : Task G} {l l' : RoundLog G}
/-- The logs hold the same messages and common parts. -/
def Twin' (l l' : RoundLog G) : Prop := ∀ n : ℕ, (l.rounds[n]?).map (fun y => (y.1, y.2.broadcast)) = (l'.rounds[n]?).map fun y => (y.1, y.2.broadcast)
theorem Twin'.elim (e : Twin' l l') (n : ℕ) (a : α) (f : (Party G → Message G) → Broadcast G → α) :
    l.rounds[n]?.elim a (fun y => f y.1 y.2.broadcast) = l'.rounds[n]?.elim a fun y => f y.1 y.2.broadcast := by
  have := congrArg (·.elim a fun y => f y.1 y.2) (e n)
  cases u : l.rounds[n]? <;> cases v : l'.rounds[n]? <;> simp_all
theorem Twin'.read (e : Twin' l l') : l.read t = l'.read t := by
  funext n b j s
  unfold RoundLog.read
  rw [e.elim 2 {} fun _ r => r]
  simp only [fun i g => e.elim 1 (0 : Twin) fun m _ => (m i).toCoordinator ((t.slots - 1) * g + s - 1)]
theorem Twin'.gives (e : Twin' l l') : l.gives t = l'.gives t := by funext n b d j; unfold RoundLog.gives; rw [e.read]
theorem Twin'.clear (e : Twin' l l') : l.clear t = l'.clear t := by funext b; unfold RoundLog.clear; rw [e.read]
theorem Twin'.squares (e : Twin' l l') : l.SquaresOk t = l'.SquaresOk t := by funext b; unfold RoundLog.SquaresOk; rw [e.read]
theorem Twin'.audit (e : Twin' l l') (r b) : (l.audit t r b).2 = (l'.audit t r b).2 := by
  have : l.roundingSum t = l'.roundingSum t := by
    funext n; unfold RoundLog.roundingSum; simp only [fun i => e.elim 2 (0 : Fq) fun m _ => ((m i).toCoordinator n).2]
  unfold RoundLog.audit; rw [this]
/-- Each reply from round 2 on was formed from the messages of its round. -/
structure Built (t : Task G) (l : RoundLog G) : Prop where
  head : l.rounds.head? = some (fun _ => {}, {})
  formed : ∀ n y, 1 ≤ n → l.rounds[n]? = some y → y.2.broadcast = (replyTo t false y.1 y.2.broadcast).broadcast ∧
    (∀ j, (y.2.priv j).received = if t.slots = 0 then ((replyTo t false y.1 {}).priv j).received
      else fun d _ => RoundLog.gives t { rounds := l.rounds.take n } (n + 1) y.1 d j) ∧
    (t.slots ≠ 0 → n = 10 → y.2.broadcast.word = RoundLog.clear t { rounds := l.rounds.take n } y.1) ∧
    (n = 2 → t.attempts ≤ 32 → #y.2.broadcast.audited = t.audits ∧ y.2.broadcast.audited ⊆ range t.candidates)
/-- Why the coordinator sent End. -/
def Cause (t : Task G) (i : Party G) (l : RoundLog G) : Prop := 3 ≤ l.rounds.length ∧ ((t.plan.party t i).after l.gots = .fail ∨
  (∃ p y, l.rounds = p ++ [y] ∧ p.length = 2 ∧ ¬ RoundLog.SquaresOk t { rounds := p } y.1) ∨
  ∃ p y, l.rounds = p ++ [y] ∧ p.length = 3 ∧ ¬ (RoundLog.audit t { rounds := p } (p[2]?.elim {} (·.2.broadcast)) y.1).2)
variable (a : CorruptReply G) (o : Party G → PartyState G)
def round (t : Task G) (p : List ((Party G → Message G) × View G)) (y : (Party G → Message G) × View G) : (Party G → Message G) × View G :=
  (y.1, { y.2 with priv := fun j => if t.slots = 0 then (formReply t false a y.1 y.2.broadcast).priv j else
    { (formReply t false a y.1 y.2.broadcast).priv j with received := fun d _ => RoundLog.gives t { rounds := p } (p.length + 1) y.1 d j } })
/-- The log in the form of Model/Coordinator. -/
def relog (t : Task G) (l : RoundLog G) : RoundLog G :=
  ⟨l.rounds.mapIdx fun n y => round a t (l.rounds.take n) y, fun i => (o i).streams, fun i => (o i).dither⟩
variable {a o}
theorem relog_at (n : ℕ) : (relog a o t l).rounds[n]? = (l.rounds[n]?).map (round a t (l.rounds.take n)) := by simp [relog, List.getElem?_mapIdx]
theorem relog_length : (relog a o t l).rounds.length = l.rounds.length := by simp [relog]
theorem twin_take (n : ℕ) (x y) : Twin' ⟨(relog a o t l).rounds.take n, x, y⟩ { rounds := l.rounds.take n } := fun k => by
  simp only [List.getElem?_take]
  split_ifs
  · rw [relog_at, Option.map_map]; rfl
  · rfl
theorem relog_casts : (relog a o t l).rounds.map (·.2.broadcast) = l.rounds.map (·.2.broadcast) :=
  List.ext_getElem? fun n => by rw [List.getElem?_map, List.getElem?_map, relog_at, Option.map_map]; rfl
theorem relog_made (b : Built t l) : Made t (relog a o t l) := fun n y e => by
  rw [relog_at] at e
  obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
  have lt : n < l.rounds.length := (List.getElem?_eq_some_iff.1 ex).1
  have len : ((relog a o t l).rounds.take n).length = n := by rw [List.length_take, relog_length]; omega
  have len' : (l.rounds.take n).length = n := by rw [List.length_take]; omega
  refine ⟨a, ?_, ?_, fun k u => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | pos
    · have := b.head; rw [List.head?_eq_getElem?, ex] at this; cases this
      show ({} : Broadcast G) = { sum := _, list := _ }
      congr 1
      · exact (sum_eq_zero fun _ _ => rfl).symm
      · funext j; split_ifs <;> rfl
    · exact (b.formed n x pos ex).1
  · show (fun j => _) = _
    rw [(twin_take n _ _).gives, len]; dsimp only [round]; rw [len']
  · rw [(twin_take n _ _).clear]
    exact (b.formed n x (by dsimp only at u; omega) ex).2.2.1 k (len.symm.trans u)
theorem relog_drawn (b : Built t l) (k : t.attempts ≤ 32) : Drawn' t (relog a o t l) := fun y e => by
  rw [Option.mem_def, relog_at] at e
  obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
  exact (b.formed 2 x (by omega) ex).2.2.2 rfl k
theorem receives_zero (t : Task G) (x y) : t.receives 0 x y = x := by
  unfold Task.receives
  split_ifs with k z
  · cases z
  · rfl
  · funext b j n
    have := (Find.place_two t b).1
    exact if_neg fun u => by rw [show 0 + 2 = 2 from rfl, this] at u; omega
theorem fold_congr {γ : Type} (f g : γ × ℕ → Bool → Party G → Vals) : ∀ (p : List (γ × ℕ)) (x), (∀ y ∈ p, y.2 = 0 ∨ f y = g y) →
    p.foldl (fun x y => t.receives y.2 x (f y)) x = p.foldl (fun x y => t.receives y.2 x (g y)) x
  | [], _, _ => rfl
  | y :: p, x, u => by
    rw [List.foldl_cons, List.foldl_cons, fold_congr f g p _ fun z m => u z (.tail _ m)]
    rcases u y (.head _) with e | e
    · rw [e, receives_zero, receives_zero]
    · rw [e]
theorem relog_fold (b : Built t l) (i : Party G) : (relog a o t l).rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0 =
    l.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0 := by
  have : (relog a o t l).rounds.zipIdx = l.rounds.zipIdx.map fun y => (round a t (l.rounds.take y.2) y.1, y.2) :=
    List.ext_getElem? fun n => by simp only [List.getElem?_map, List.getElem?_zipIdx, relog_at, Option.map_map]; cases l.rounds[n]? <;> simp
  rw [this, List.foldl_map]
  refine fold_congr (fun y => ((round a t (l.rounds.take y.2) y.1).2.priv i).received) (fun y => (y.1.2.priv i).received) _ _ fun y m => ?_
  rcases Nat.eq_zero_or_pos y.2 with e | pos
  · exact .inl e
  have ex : l.rounds[y.2]? = some y.1 := List.mk_mem_zipIdx_iff_getElem?.1 m
  have len : (l.rounds.take y.2).length = y.2 := by rw [List.length_take]; have := (List.getElem?_eq_some_iff.1 ex).1; omega
  refine .inr ?_
  rw [(b.formed _ _ pos ex).2.1 i]
  dsimp only [round]
  split_ifs
  · rfl
  · rw [len]
theorem mem_partners {i j : Party G} : j ∈ partners t i ↔ t.SharesKeys i j := by
  simp only [partners, others, List.mem_filter, mem_sort, decide_eq_true_eq, Task.SharesKeys]; tauto
/-- With true pairs and no message that differs, the failure has one of two causes. -/
theorem cause_bad (a : CorruptReply G) (hG : G.Ok) (hb : t.Batch) {i : Party G} (hi : i ∈ t.signers) (b : Built t l) (why : Cause t i l)
    (held : ∀ j ∈ t.parties, (o j).received = l.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0)
    (out : ∀ j ∉ t.parties, o j = ⟨0, 0, 0⟩) (pairs : ∀ i ∈ t.parties, ∀ j, t.SharesKeys i j → (o i).streams j = ((o j).streams i).swap)
    (same : ∀ j ∈ t.parties, l.rounds.length ≤ (List.zipWith (fun s y => s.body (o j) ≠ y.1 j)
      (replayed (t.plan.party t j) (l.rounds.map (·.2.broadcast))) l.rounds).tail.findIdx id + 1) :
    BadOf t (totalsOf t o) ∨ ∃ x ∈ l.rounds[2]?, RowEvent t x.2.broadcast (residues t o) := by
  have few : t.attempts ≤ 32 := by obtain ⟨ok, S, key, K, rfl⟩ := hb; exact ok.2.2.2.2.1
  let w (j : Party G) : Response G := if j ∈ t.parties then .disclosed (o j).streams (o j).dither else .quiet
  have own : (relog a o t l).shownOwn t w = o := funext fun j => by
    unfold RoundLog.shownOwn
    by_cases m : j ∈ t.parties
    · simp only [w, if_pos m]; rw [relog_fold b, ← held j m]
    · simp only [w, if_neg m]; exact (out j m).symm
  have clean : (relog a o t l).Clean t w := by
    refine ⟨fun j m => ⟨_, _, if_pos m⟩, fun _ _ _ _ => by rw [own]; rfl, fun _ _ _ _ => by rw [own]; rfl, by rw [own]; exact pairs, fun j m n h1 h2 => ?_⟩
    obtain ⟨s, e, y, ey, u⟩ := Find.replay_of (same j m) n h1 (relog_length (a := a) (o := o) ▸ h2)
    exact ⟨s, by rw [RoundLog.sentOf, relog_casts]; exact e, round a t _ y, by rw [Option.mem_def, relog_at, ey]; rfl, by rw [own]; exact u⟩
  have split {p : List ((Party G → Message G) × View G)} {y} (e : l.rounds = p ++ [y]) : (relog a o t l).rounds = (relog a o t l).rounds.take p.length ++ [round a t p y] := by
    have u : (relog a o t l).rounds[p.length]? = some (round a t p y) := by rw [relog_at, e, List.getElem?_concat_length, List.take_left']; rfl; rfl
    have v := List.take_add_one (l := (relog a o t l).rounds) (i := p.length)
    rwa [u, List.take_of_length_le (by rw [relog_length, e]; simp)] at v
  have lenp {p : List ((Party G → Message G) × View G)} {y} (e : l.rounds = p ++ [y]) : ((relog a o t l).rounds.take p.length).length = p.length := by
    rw [List.length_take, relog_length, e]; simp
  have twin {p : List ((Party G → Message G) × View G)} {y} (e : l.rounds = p ++ [y]) (x z) : Twin' ⟨(relog a o t l).rounds.take p.length, x, z⟩ { rounds := p } := by
    have := twin_take (a := a) (o := o) (t := t) (l := l) p.length x z
    rwa [show l.rounds.take p.length = p by rw [e, List.take_left' rfl]] at this
  obtain ⟨three, fail | ⟨p, y, e, len, bad⟩ | ⟨p, y, e, len, bad⟩⟩ := why
  · refine .inl (own ▸ Find.clean_badOf planned hG hb clean (relog_made b) (relog_drawn b few) (by rw [relog_length]; exact three) hi (.inl ?_))
    have : (relog a o t l).gots = l.gots := by
      have := congrArg (List.map fun r : Broadcast G => (r, r.list)) (relog_casts (a := a) (o := o) (t := t) (l := l))
      rwa [List.map_map, List.map_map] at this
    rw [this]; exact fail
  · refine .inl (own ▸ Find.clean_badOf planned hG hb clean (relog_made b) (relog_drawn b few) (by rw [relog_length]; exact three) hi
      (.inr ⟨_, _, split e, (lenp e).trans len, ?_⟩))
    rw [(twin e _ _).squares]; exact bad
  · let h₀ : RoundLog G := { relog a o t l with rounds := (relog a o t l).rounds.take p.length }
    have back : ({ h₀ with rounds := h₀.rounds ++ [((round a t p y).1, (round a t p y).2)] } : RoundLog G) = relog a o t l := by
      show RoundLog.mk _ _ _ = RoundLog.mk _ _ _
      congr 1; exact (split e).symm
    have two : h₀.rounds[2]?.elim ({} : Broadcast G) (·.2.broadcast) = p[2]?.elim ({} : Broadcast G) (·.2.broadcast) := (twin e _ _).elim 2 {} fun _ r => r
    obtain ⟨x, ex⟩ : ∃ x, p[2]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have := Find.clean_audit hG hb h₀ (round a t p y).1 (round a t p y).2 (w := w) (back ▸ clean) (back ▸ relog_made b)
      (fun z m => relog_drawn (a := a) (o := o) b few z (by rw [Option.mem_def, List.getElem?_take, if_pos (by omega)] at m; exact m)) ((lenp e).trans len)
      (by rw [two, (twin e _ _).audit]; exact bad)
    rw [back, own, two, ex] at this
    exact .inr ⟨x, by rw [Option.mem_def, e, List.getElem?_append_left (by omega), ex], this⟩
end MoulinMajority.Sealed.Identify.Split
