import MoulinMajority.Sealed.Identify.Proof.CarriesRoot
import MoulinMajority.Sealed.Identify.Proof.EndsSign
/-! # The verdict on misses in the game, as a program -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Common.Hop MoulinMajority.Linking.Mch
open MoulinMajority.Sessions (Room types)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

/-- A transcript, with what the parties held before the commit point and their points after it. -/
abbrev Cand (G : Setup) := Transcript G × (Party G → PartyState G) × (Party G → OutputShares)
def cands (z : GameState G) : List (Cand G) := ((z.1.runs.map (·.transcript)).toFinset ×ˢ
  (Fintype.piFinset fun _ => insert ⟨0, 0, 0⟩ (z.1.runs.map z.1.own).toFinset) ×ˢ Fintype.piFinset fun _ => insert 0 (z.2.runs.map (·.own.2)).toFinset).toList
def candCode (m : Bytes) (x : Cand G) : X Prop := match x.1.task, (List.range 32).find? (toldOf x.1 · ≠ none) with
  | .batch _ key _, some τ => missCode x.1.task key (secretOf x.1.task.signers x.1.task.f x.2.2) (partOf x.1 x.2.1 τ) τ m
  | _, _ => pure False
/-- The candidate sits in the game under a key of the list, with this task, identifier and first salt. -/
def Placed (keys : List KeyInfo) (z : GameState G) (u : Task G) (rid salt : Dig) (x : Cand G) : Prop := SitsAt z x.1 x.2.1 x.2.2 ∧ Rounds x.1.task ∧
  (∃ S key K, x.1.task = .batch S key K ∧ key ∈ keys) ∧ x.1.past ≠ [] ∧ x.1.task = u ∧ (x.1.reply 1).sid = rid ∧ (x.1.reply 2).sid = salt
def Chosen {n : ℕ} (s : Salts n) (k : ℕ) (y : List KeyInfo × Asked) (z : GameState G) (P : Cand G → Prop) : Prop :=
  (y.2.map (·.1)).Nodup ∧ ∃ I ∈ powersetCard k (range (n - 1)), ∃ (u : ℕ → Task G) (rid : ℕ → Dig), Set.InjOn (fun i => (u i, rid i)) I ∧
    ∀ i ∈ I, (i, rid i) ∈ y.2 ∧ ∃ x, P x ∧ Placed y.1 z (u i) (rid i) (s.at i (rid i)) x
/-- A test on the values of f at the elements of a list. -/
def tally (f : β → X Prop) (l : List β) (P : List (β × Prop) → Prop) : X Bool := (fun r => decide (P r)) <$> l.mapM fun x => (x, ·) <$> f x
theorem tally_at {f : β → X Prop} (h : ∀ x, NoDraw (f x)) (g : Oracles) (l P) : fixed g (tally f l P) true = if P (l.map fun x => (x, eval g (f x))) then 1 else 0 := by
  rw [tally, Hop.fixed_eval g (Hop.noDraw_map _ (noDraw_mapM (fun x => Hop.noDraw_map _ (h x)) _)), eval_map, Seen.eval_mapM, PMF.pure_apply]
  simp only [eval_map, true_eq_decide_iff]
theorem mem_tally {f : β → Prop} {l : List β} {x} : (x, True) ∈ l.map (fun x => (x, f x)) ↔ x ∈ l ∧ f x := by
  simp only [List.mem_map, Prod.mk.injEq, eq_iff_iff, iff_true]
  exact ⟨fun ⟨_, a, b, c⟩ => b ▸ ⟨a, c⟩, fun ⟨a, c⟩ => ⟨x, a, rfl, c⟩⟩
def missVer {n : ℕ} (s : Salts n) (m : Bytes) (k : ℕ) (E : List KeyInfo × Asked → GameState G → Prop) (y : List KeyInfo × Asked) (z : GameState G) : X Bool :=
  tally (candCode m) (cands z) fun l => E y z ∧ Chosen s k y z fun x => (x, True) ∈ l
theorem noDraw_pick (r : Row) (A mu wt) : NoDraw (pickOffset r hash A mu wt : X _) := noDraw_steer' (fun _ => Hop.noDraw_call _) r A mu (some wt)
theorem noDraw_mu (pk m) : NoDraw (digest hash pk m : X _) := Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (Hop.noDraw_call _) fun _ => trivial
section
attribute [local irreducible] NoDraw pickOffset digest KeyOnly.accepts
theorem noDraw_miss (t : Task G) (key x part τ m) : NoDraw (missCode t key x part τ m) :=
  Hop.noDraw_bind (Hop.noDraw_call _) fun _ => Hop.noDraw_bind (noDraw_mu ..) fun _ => Hop.noDraw_bind (noDraw_pick ..) fun
    | none => Hop.noDraw_pure _
    | some _ => Hop.noDraw_bind (Sure.noDraw_accepts ..) fun _ => Hop.noDraw_pure _
end
attribute [local irreducible] missCode
theorem noDraw_cand (m) (x : Cand G) : NoDraw (candCode m x) := by
  unfold candCode; split
  exacts [noDraw_miss .., trivial]
variable {n k : ℕ} {s : Salts n} {m : Bytes} {E : List KeyInfo × Asked → GameState G → Prop} {y : List KeyInfo × Asked} {z : GameState G} {g : Oracles}
theorem cand_at {x : Cand G} {S key K τ} (t : x.1.task = .batch S key K) (f : (List.range 32).find? (toldOf x.1 · ≠ none) = some τ) :
    candCode m x = missCode x.1.task key (secretOf x.1.task.signers x.1.task.f x.2.2) (partOf x.1 x.2.1 τ) τ m := by
  obtain ⟨⟨_, past⟩, x⟩ := x
  cases t
  unfold candCode
  rw [f]
theorem cand_none {x : Cand G} (f : (List.range 32).find? (toldOf x.1 · ≠ none) = none) : candCode m x = pure False := by
  unfold candCode
  rw [f]; split
  · rename_i e; cases e
  · rfl
attribute [local irreducible] candCode
theorem missVer_at : fixed g (missVer s m k E y z) true = if E y z ∧ Chosen s k y z (fun x => x ∈ cands z ∧ eval g (candCode m x)) then 1 else 0 := by
  rw [missVer, tally_at (noDraw_cand m)]
  simp only [mem_tally]
/-- With one session for each identifier, reported keys and no stray salt, all tagged sessions miss. -/
theorem allMiss_of (hG : G.Ok) (told : ∀ key ∈ y.1, ∃ j, (j, key) ∈ z.2.reports) (one : OneSession z.1) (far : ¬ Stray s y.2 z.1)
    (h : Chosen s k y z fun x => x ∈ cands z ∧ eval g (candCode m x)) (l : ℕ) :
    ∃ I ∈ powersetCard k (range (n - 1)), ∀ J ∈ powersetCard l I, AllMiss g z (fun rid u => ∃ i ∈ J, u = s.at i rid) m l := by
  obtain ⟨nd, I₀, hI₀, u, rid, inj₀, all₀⟩ := h
  refine ⟨I₀, hI₀, fun I hJ => ?_⟩
  have sub := (mem_powersetCard.1 hJ).1
  have hI : I ∈ powersetCard l (range (n - 1)) := mem_powersetCard.2 ⟨sub.trans (mem_powersetCard.1 hI₀).1, (mem_powersetCard.1 hJ).2⟩
  have inj := inj₀.mono (coe_subset.2 sub)
  have all (i) (hi : i ∈ I) := all₀ i (sub hi)
  have run (i) (hi : i ∈ I) : ∃ x : Cand G, eval g (candCode m x) ∧ Placed y.1 z (u i) (rid i) (s.at i (rid i)) x ∧ ∃ a ∈ z.1.runs, a.transcript = x.1 ∧ a.result.isSome := by
    obtain ⟨-, x, ⟨-, c⟩, p⟩ := all i hi
    obtain ⟨j, hj, nj⟩ := MoulinMajority.Threshold.exists_honest hG (p.1.2.1.after hG)
    rw [Task.after_old] at hj
    obtain ⟨⟨a, ma, -, ta, ra, -⟩, -⟩ := p.1.2.2 j (mem_sdiff.2 ⟨hj, nj⟩)
    exact ⟨x, c, p, a, ma, ta, ra⟩
  have last {d : Transcript G} (ne : d.past ≠ []) : ∃ J, d.sid = some J ∧ J.1 = d.task ∧ J.2.2 = (d.reply 1).sid := by
    obtain ⟨l, r, e⟩ := (List.eq_nil_or_concat' d.past).resolve_left ne
    exact ⟨_, by rw [Transcript.sid, e, List.getLast?_concat]; rfl, rfl, by simp [Transcript.reply, e]⟩
  have sid (i) (hi : i ∈ I) : ∃ J : SessionId G, (J.1, J.2.2) = (u i, rid i) ∧ J ∈ (z.1.runs.filterMap (·.transcript.sid)).toFinset ∧
      Tagged (fun rid u => ∃ i ∈ I, u = s.at i rid) z.1 J := by
    obtain ⟨x, -, ⟨-, -, ⟨S, key, K, t, -⟩, ne, e₀, e₁, e₂⟩, a, ma, ta, ra⟩ := run i hi
    rw [← ta] at t ne e₀ e₁ e₂
    obtain ⟨J, hJ, f₀, f₁⟩ := last ne
    exact ⟨J, Prod.ext (f₀.trans e₀) (f₁.trans e₁), List.mem_toFinset.2 (List.mem_filterMap.2 ⟨a, ma, hJ⟩), a, ma, hJ, ra, ⟨S, key, K, t⟩, i, hi, e₁ ▸ e₂⟩
  have : Nonempty (SessionId G) := ⟨⟨.keygen 0, fun _ => none, 0⟩⟩
  choose! J eJ mJ tJ using sid
  refine ⟨(mem_powersetCard.1 hI).2 ▸ card_le_card_of_injOn J (fun i hi => mem_coe.2 (mem_filter.2 ⟨mJ i hi, tJ i hi⟩))
    fun i hi i' hi' e => inj hi hi' ((eJ i hi).symm.trans (e ▸ eJ i' hi')), ?_⟩
  rintro L ⟨b, mb, sb, -, bt, i, hi, tag⟩
  have lt : i < n := (mem_range.1 ((mem_powersetCard.1 hI).1 hi)).trans_le (Nat.sub_le ..)
  have asked : (i, (b.transcript.reply 1).sid) ∈ y.2 := by_contra fun u => far ⟨b, mb, i, lt, u, tag⟩
  have same : (b.transcript.reply 1).sid = rid i := congrArg Prod.snd (List.inj_on_of_nodup_map nd asked (all i hi).1 rfl)
  obtain ⟨x, c, ⟨sits, rd, ⟨S, key, K, t, kept⟩, ne, -, e₁, -⟩, a, ma, ta, -⟩ := run i hi
  have e := one b mb a ma bt ⟨S, key, K, ta ▸ t⟩ (fun u => by simp [Transcript.sid, u] at sb) (ta ▸ ne) (by rw [same, ta, e₁])
  rcases f : (List.range 32).find? (toldOf x.1 · ≠ none) with _ | τ
  · rw [cand_none f] at c; exact c.elim
  rw [cand_at t f] at c
  exact ⟨x.1, _, _, S, key, K, τ, by rw [← ta, ← e, sb], sits, t, rd, told key kept, f, (Hop.fixed_eval g (noDraw_miss ..)).trans (congrArg PMF.pure (eq_true c))⟩
end MoulinMajority.Sealed.Identify
