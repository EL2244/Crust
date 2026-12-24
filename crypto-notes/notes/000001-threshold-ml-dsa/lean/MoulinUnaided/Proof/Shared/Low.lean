import Moulin.Proof.Chain.TopJoin
import Moulin.Proof.Chain.TopSecret
import Moulin.Proof.Engine.WholeJoin
import Moulin.Proof.Majority.Roster.Half
import MoulinUnaided.Proof.Box.Gadget
import MoulinUnaided.Proof.Join.Boxed
import MoulinUnaided.Proof.Shared.Calls
import MoulinUnaided.Proof.Shared.Lax
import MoulinUnaided.Proof.Signer.G.TopClash
import MoulinUnaided.Whole.Parts.Rules
open Moulin.Engine Moulin.Proof Moulin.Proof.Box MoulinUnaided.Box MoulinUnaided.Engine.Shared MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.LatticeCommit MoulinUnaided.Whole.PadLayer MoulinUnaided.Whole.Parts.Layouts MoulinUnaided.Whole.Parts.Shapes MoulinUnaided.Whole.ProtocolLayer MoulinUnaided.Whole.Relaxed
noncomputable section
namespace MoulinUnaided.Whole.Parts
open Classical Finset Shared.Games _root_.Common MoulinUnaided.Box MoulinUnaided.Join
open scoped ENNReal
open Moulin.Engine (Task Face Act Numbers)
open MoulinUnaided.Engine.Shared (GivesLax simulator)
open MoulinUnaided.Whole.CrsLayer (upper marks plain entire swapping naming)
open MoulinUnaided.Whole.Relaxed (keeping)
open Moulin.Engine.Maj (Hubs Relaxed)
open MoulinUnaided.Whole.SeedLayer (lower pulled Narrow)
open MoulinUnaided.Whole.KeyStore (Store)
open _root_.Common (Layer Game Gains Nothing Sends)
open Common.Hop (Tools)
open Moulin.Proof.Box (X)
open MoulinUnaided.Whole.Parts.Layouts (relay)
variable {G : Box.Setup} {α : Type}

variable (D : Finset (Fin 256)) (nb : ℕ)
abbrev Inner (G : Box.Setup) (α : Type) := Unit → Prog (Act (upper (ProtocolLayer.face G))) LatticeCommit.Reply α
abbrev coinsOf := CrsLayer.plain (F := ProtocolLayer.face G) (α := α) D sidOf (fun no => (recOf no).run) nb
def boxedOf (B : Inner G α) : CheckKeys.Caller G (Names G) (Store D (eng G)) α :=
  (keeping (Keyed G D) α).run ((Engine.Shared.simulator (F := coordinator (Keyed G D)) (CrsLayer.naming D (eng G)) (rules G nb)).run ((coinsOf D nb).run B))
abbrev chance (last : α → Box.State G → X Bool) := CheckKeys.chance (G := G) Store.ring (withTrapdoors D) last
abbrev late := Half.late (G := G) (α := α) Store.ring (withTrapdoors D)
abbrev ownOf (out : α → Sim G → Box.Boxed Output) := CheckKeys.own (G := G) Store.ring (withTrapdoors D) out
def engineOf (last : α → Box.State G → X Bool) (B : Inner G α) (x : ℝ) : ℝ :=
  let K := coordinated (pulled (ProtocolLayer.bound false last) Store.ring (withTrapdoors D)); let ν := CrsLayer.naming D (eng G)
  trapdoorTerms ν (rules G nb) K ((coinsOf D nb).run B) + soundnessError nb +
    factor nb * (hidingTerms ν (rules G nb) K ((coinsOf D nb).run B) + x)
abbrev behind (u : Gains) (N : ℕ) : Gains := u.under (max · 1) (N + 2)
def signingOf (B : Inner G α) (C : Chain.Constants) (a : ℝ) (u : Gains) (N : ℕ) (out : α → Sim G → Box.Boxed Output) : ℝ :=
  checks G + 2 * hides G + Chain.bound G.caps C a ((behind u N).under id (131 * 1024 * (5 * N + 16)))
    (131 * 32 * (5 * N + 16)) ((ownOf D out).run (boxedOf D nb B))
def blank : Store D (eng G) := ⟨0, fun _ => 0, 0⟩
theorem open_hub : Open (coordinator (Keyed G D)) (Sum.elim (fun y => Join.Ask.isOra y.1) fun _ => false) := by
  refine ⟨fun y h => ?_, fun e n h v x => ?_⟩
  · rcases y with ⟨y | _ | _, _⟩ | _
    · exact ⟨y, rfl⟩
    all_goals cases h
  · rcases x with _ | _
    · exact ⟨h _ nofun, fun _ => trivial⟩
    · cases v
      exacts [trivial, ⟨h _ nofun, fun _ => trivial⟩]

def Hides (i : Names G) (j : Box.Party G) : Prop :=
  j ∉ G.C ∧ ((∃ n, i = .inr n) ∨ i = .inl false ∧ lead (G.on (G.home j)) = some j)
def Covers : Prop := ∀ (G : Box.Setup) (α : Type) D nb (B : Inner G α), Half.Covered Hides (boxedOf D nb B)
def Carried : Prop := ∀ (G : Box.Setup) (α : Type) (last : α → Box.State G → X Bool), let K := ProtocolLayer.bound false last; let K' := ProtocolLayer.bound true last
  (∀ B, (Game.on K'.ν K'.init K'.around K'.last).chance B = (Game.on K.ν K.init K.around K.last).chance B) ∧ Narrow K ∧
  K.ideal.Profile (Join.Ask.isOra ·.1) (fun _ => false) (fun _ => 1) ∧ ∀ (ι Y : Type) (ring : Y → ι → _) k,
    (∀ B, (pulled K ring k).ideal.chance B = CheckKeys.chance ring k last B) ∧ ∀ nb, G.Ok →
      (pulled K ring k).IdealRules (rules G nb).lay ∧ (Unmarked last → Relaxed (pulled K ring k) (rules G nb).lay False)
structure Low : Prop where
  (gives : GivesLax) (hubs : Hubs) (fits : ∀ G nb, (rules G nb).Ok) (named : CrsLayer.Named)
  (swap : CrsLayer.Swaps) (committed : Committed)
  (coins : CrsLayer.Passing) (stored : Stored)
  (carried : Carried) (covers : Fact Covers) (hidden : Half.Hidden) (simulated : Half.Simulated) (halves : Half.Passing)
  (binds : CheckKeys.Passing) (padded : Padded) (pads : PadLayer.Passing)
attribute [local irreducible] layoutOf placing Game.chance Layer.run soundnessError
variable (T : Tools) (P : Low)
include P in
theorem good (ok : G.Ok) : Half.Good (G := G) Store.ring (withTrapdoors D) Hides ((G.coins + 2) * 256 / 2 ^ 257) := by
  obtain ⟨a, b, b', c⟩ := P.stored (eng G) D ((serves G).2.2.2 ok)
  refine ⟨by positivity, a, (·.gap), fun y i j h => ?_, c.trans_eq ?_⟩
  · obtain ⟨h, ⟨n, rfl⟩ | ⟨rfl, e⟩⟩ := h
    · have m : j ∈ (eng G).on (G.home j) \ (eng G).C := mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, rfl⟩, h⟩
      exact le_trans (single_le_sum (f := fun j => ENNReal.ofReal (gap ((y.ring (.inr n)).1 j)))
        (fun _ _ => bot_le) m) (b y n (G.home j))
    · exact b' y _ j e
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_pow zero_le_two]
  simp only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]

include T in
theorem step {I I' Q Q' β β' E : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R β I' R' β') (s : L.σ) {o o' c w m}
    {data : L.σ → E} (r : ∃ ans, L.Reads o o' data ans c) (a : L.Steps o (Sum.elim o' fun _ => true) (fun _ => True) w)
    (b : L.Steps o (onBelow (!o' ·)) (fun _ => True) m) {B v N} (hv : Gains.Bounds v o B) (hs : Sends o B N) :
    (v.under c (w * (N + 2))).Bounds o' (L.run B) ∧ Sends o' (L.run B) (m * (N + 2)) := by
  obtain ⟨ans, r⟩ := r
  have p := T.passes _ _ _ _ _ _ _ _ L _ _ c (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r).1
  exact ⟨p.1 ⟨s⟩ B v _ ((T.owns _ _ _ _ _ _ _ _ L _ _ B N hs).1 _ _ (Chain.steps_below a)) hv,
    p.2.1 B _ ((T.owns _ _ _ _ _ _ _ _ L _ _ B N hs).1 _ _ b)⟩
theorem out_calls (c b) (m : Sim G) : Law.Calls c (pure (Sim.last b m) : Box.Boxed Output) 1 := trivial
variable {D nb} {B : Inner G α} {u : Gains} {N : ℕ} (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B)
  (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N)
include P hv hs in
theorem near_of {last : α → Box.State G → X Bool} (ok : G.Ok) (hu : Unmarked last) {x} (h : chance D last (boxedOf D nb B) ≤ x) :
    Near ((CrsLayer.entire D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound true last) (rules G nb)).chance B) (engineOf D nb last B x)
      (G.coins * max 0 (u.freshX 1 (2 * N + 4) 1 (1 / 2 ^ 512)) + max 0 (u.freshX 1 (N + 2) (3 * nb) (1 / 2 ^ 512)))
      (trapdoorTerm D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false last) (rules G nb) B + swapping (eng G) nb +
        G.coins * max 0 (u.freshE 1 (2 * N + 4) 1 (1 / 2 ^ 512)) + max 0 (u.freshE 1 (N + 2) (3 * nb) (1 / 2 ^ 512)) +
        (G.coins ^ 2 + 9 * nb ^ 2) / 2 ^ 512) := by
  have e := (serves G).2.2.2 ok
  obtain ⟨same, narrow, profile, more⟩ := P.carried G α last
  rw [P.swap _ _ _ _ _ _ _ _ _ _ same]
  have h5 := P.committed _ _ α D sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false last) (rules G nb) Join.Ask.isOra
    B _ _ e (P.fits G nb) narrow (fun c => ((more _ _ _ (pure c)).2 nb ok).1) profile hv hs
  obtain ⟨a1, -, a3, -⟩ := P.hubs _ _ α (pulled (ProtocolLayer.bound false last) Store.ring (withTrapdoors D)) fun _ => false
  have h6 := P.gives _ _ α (CrsLayer.naming D (eng G)) (coordinated (pulled (ProtocolLayer.bound false last) Store.ring (withTrapdoors D))) (rules G nb)
    ((coinsOf D nb).run B) e (P.named _ D e) (P.fits G nb) (a1 _ (((more _ _ _ _).2 nb ok).2 hu))
  rw [a3, (more _ _ _ _).1] at h6
  exact near_mono h5 (h6.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl h) (Real.exp_pos _).le)))
include T P hv hs in
theorem backs : (behind u N).Bounds (Join.Ask.isOra ·.1) (boxedOf D nb B) ∧
    Sends (Join.Ask.isOra ·.1) (boxedOf D nb B) (5 * N + 14) := by
  obtain ⟨a1, a2, a3⟩ := P.coins (eng G) (ProtocolLayer.face G) α D sidOf (fun no => (recOf no).run) nb Join.Ask.isOra
  obtain ⟨v2, s2⟩ := step T _ ((blank D, ⟨0, 0, 0, 0, 0, 0, 0⟩), .empty, fun _ => none, fun _ => none, false) a1 a2 a3 hv hs
  obtain ⟨v3, s3⟩ := step T (Engine.Shared.simulator (F := coordinator (Keyed G D)) (CrsLayer.naming D (eng G)) (rules G nb))
    ((⟨0, 0, 0, 0, 0, 0, 0⟩, fun _ _ => (fun _ => 0, fun _ => 0)), ⟨[], [], [], []⟩) ⟨_, reads _ (open_hub D) _⟩
    (Shapes.steps _ (open_hub D) _ _ fun _ h => (congrArg Bool.toNat (Bool.eq_false_iff.2 h)).le)
    (Shapes.steps _ (open_hub D) _ _ fun _ _ => Bool.toNat_le _) v2 s2
  obtain ⟨-, -, -, b1, b2, b3⟩ := P.hubs _ _ α (pulled (ProtocolLayer.bound false fun _ _ => pure false) Store.ring (withTrapdoors D))
    (Join.Ask.isOra ·.1)
  obtain ⟨v4, s4⟩ := step T (keeping (Keyed G D) α) none b1 b2 b3 v3 s3
  refine ⟨?_, fun i => Law.calls_mono (s4 i) (by omega)⟩
  refine (congrArg (Gains.Bounds · _ _) ?_).mp v4
  simp only [Gains.under, id, Bool.toNat_false, zero_mul, mul_zero, add_zero, one_mul, add_assoc]
def ideal (B : CheckKeys.Caller G (Names G) (Store D (eng G)) α) : Attacker G α := (relay G).run (PadLayer.plain.run ((late D).run B))
include P in
theorem ideal_eq {last : α → Box.State G → X Bool} (hb : Join.Blind last) (hu : Unread last) (B) :
    (padded false last).ideal.chance ((late D).run B) = (Box.game last).chance (ideal B) := by
  rw [P.padded G α last _ hu, Join.boxed G α last _ hb, ideal, relay_run]
include T P hv hs in
theorem box_le (box : Chain.Bound) {C a} (hG : Chain.TheoremG C) (hM : Chain.Mixes) (h1 : 1 < a) (h2 : a ≤ 2 ^ 16)
    {out : α → Sim G → Box.Boxed Output} (ho : ∀ c b m, Law.Calls c (out b m) 1) :
    (Moulin.Proof.Box.signs G.caps).chance ((ownOf D out).run (boxedOf D nb B)) + checks G + 2 * hides G ≤ signingOf D nb B C a u N out := by
  obtain ⟨v1, s1⟩ := backs T P hv hs (D := D) (nb := nb)
  obtain ⟨a1, a2, a3⟩ := (P.binds G α _ _ _ _).2.1 out ho
  obtain ⟨v2, s2⟩ := step T (ownOf D out) (blank D, [], CheckLayer.start (([], fun _ => (∅, 0)), .init)) a1 a2 a3 v1 s1
  have := box G.caps C a hG hM h1 h2 _ _ _ v2 s2
  rw [show 5 * N + 14 + 2 = 5 * N + 16 from rfl] at this
  unfold signingOf
  linarith
include T P hv hs in
theorem ideals : ((behind u N).under id (2 * (5 * N + 16))).Bounds Box.Call.isOra (ideal (boxedOf D nb B)) ∧
    Sends Box.Call.isOra (ideal (boxedOf D nb B)) (1300 * N + 4422) := by
  obtain ⟨v1, s1⟩ := backs T P hv hs (D := D) (nb := nb)
  obtain ⟨a1, a2, a3⟩ := P.halves G α _ _ Store.ring (withTrapdoors D)
  obtain ⟨v2, s2⟩ := step T (late D) (blank D, [], [], ⟨[], 0, fun _ _ => .idle, 0⟩) a1 a2 a3 v1 s1
  obtain ⟨b1, b2, b3, -⟩ := P.pads G α
  obtain ⟨v3, s3⟩ := step T PadLayer.plain ([], fun _ => (∅, 0)) b1 b2 b3 v2 s2
  obtain ⟨-, -, -, c1, c2, c3⟩ := Layouts.profiles G 0 α
  obtain ⟨v4, s4⟩ := step T (relay G) () c1 c2 c3 v3 s3
  refine ⟨?_, fun i => Law.calls_mono (s4 i) (by omega)⟩
  refine (congrArg (Gains.Bounds · _ _) ?_).mp v4
  simp only [Gains.under, id, zero_mul, mul_zero, add_zero, add_assoc]
omit hv hs

section
variable {C : Chain.Constants} {a : ℝ} (box : Chain.Bound) (ok : G.Ok) (hG : Chain.TheoremG C) (hM : Chain.Mixes) (h1 : 1 < a)
  (h2 : a ≤ 2 ^ 16)
include T P box ok hG hM h1 h2
theorem unmet_le {B : Inner G Claim} (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B)
    (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N) :
    chance D (Box.verdict Unmet) (boxedOf D nb B) ≤ signingOf D nb B C a u N fun o m => pure (Sim.last o m) := by
  linarith [P.hidden G _ _ _ _ _ _ _ _ _ (good D P ok) (P.covers.out G _ D nb B) (P.binds G Claim _ _ Store.ring (withTrapdoors D)).2.2.1,
    (P.simulated G _ _ _ _ _ _ ok (good D P ok)).1 _ (P.covers.out G _ D nb B), show hides G = CheckKeys.hides G _ from rfl,
    box_le T P hv hs box hG hM h1 h2 out_calls (D := D) (nb := nb)]
theorem unsigned_le {B : Inner G Claim} (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B)
    (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N) :
    chance D (Box.verdict Unsigned) (boxedOf D nb B) ≤ signingOf D nb B C a u N (fun o m => pure (Sim.last o m)) +
      ((behind u N).under id (2 * (5 * N + 16))).collide 1 (1024 * (1300 * N + 4424)) (1 / 2 ^ 512) := by
  have w := P.pads G Claim
  have a := P.hidden G _ _ _ _ _ _ _ _ _ (good D P ok) (P.covers.out G _ D nb B) (P.binds G Claim _ _ Store.ring (withTrapdoors D)).2.2.2.1
  have b := (P.simulated G _ _ _ _ _ _ ok (good D P ok)).1 _ (P.covers.out G _ D nb B)
  rw [ideal_eq P (serves G).2.1 w.2.2.2.2.1] at a
  rw [ideal_eq P (serves G).1 w.2.2.2.1] at b
  have i := ideals T P hv hs (D := D) (nb := nb)
  have c := clash_le T _ _ _ i.1 i.2
  linarith [split T (ideal (boxedOf D nb B)), show hides G = CheckKeys.hides G _ from rfl,
    box_le T P hv hs box hG hM h1 h2 out_calls (D := D) (nb := nb)]
theorem leaked_le (ho : ∀ c b m, Law.Calls c (Sim.leak (G := G) b m) 1) {B : Inner G Leak}
    (hv : u.Bounds (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B) (hs : Sends (marks (F := ProtocolLayer.face G) Join.Ask.isOra) B N) :
    chance D leaked (boxedOf D nb B) ≤ signingOf D nb B C a u N Sim.leak + 1 / q ^ 1280 := by
  linarith [P.hidden G _ _ _ _ _ _ _ _ _ (good D P ok) (P.covers.out G _ D nb B) (P.binds G Leak _ _ Store.ring (withTrapdoors D)).2.2.2.2.2.1,
    (P.simulated G _ _ _ _ _ _ ok (good D P ok)).2 _ (P.covers.out G _ D nb B), show hides G = CheckKeys.hides G _ from rfl,
    box_le T P hv hs box hG hM h1 h2 ho (D := D) (nb := nb)]
end
theorem silent_of (r) {B : Inner G Claim} (h : ∀ i, Leaves (· matches .found ..) (B i)) :
    Shared.Gauss.selfTarget ((Chain.toSis G.caps).run ((Chain.toCore G.caps).run ((Chain.toOne G.caps r).run
      ((ownOf D fun o m => pure (Sim.last o m)).run (boxedOf D nb B))))) = 0 := by
  let F (o : Claim) : Prop := o matches .found ..
  have d := Chain.leaves_run (coinsOf D nb) (P' := F) h fun _ _ e => e
  have e := Chain.leaves_run (Engine.Shared.simulator (F := coordinator (Keyed G D)) (CrsLayer.naming D (eng G)) (rules G nb)) (P' := F) d fun _ _ e => e
  have f := Chain.leaves_run (keeping (Keyed G D) _) (P' := F) e fun _ _ e => e
  refine Chain.silent _ r _ (Chain.leaves_run _ f fun o _ e => ?_)
  cases o
  · cases e
  · rfl
end MoulinUnaided.Whole.Parts
