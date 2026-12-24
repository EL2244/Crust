import MoulinMajority.Adaptive.Proof.LightFrame
import MoulinMajority.Adaptive.Proof.LightReads
/-! # The light simulator: steps that both simulators take alike, and the calls at a first commit -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.LightSimulator (leaves_then leaves_any leaves_mono)
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {w : World G} {n n' : Notes G} {owed : Owed G}

theorem map_leaves {Q : Type} {R : Q → Type} {P : α → Prop} {f g : α → β} (h : ∀ a, P a → f a = g a) :
    ∀ {p : Prog Q R α}, Leaves P p → f <$> p = g <$> p
  | .ret a, e => congrArg Prog.ret (h a e)
  | .draw .., e => congrArg _ (funext fun b => map_leaves h (e b))
  | .ask .., e => congrArg _ (funext fun b => map_leaves h (e b))
theorem leaves_map {Q : Type} {R : Q → Type} {P : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves (fun a => P (f a)) p) :
    Leaves P (f <$> p) := leaves_then (P := fun a => P (f a)) (f := fun a => .ret (f a)) (fun _ e => e) h
theorem bind_leaves {Q : Type} {R : Q → Type} {P : α → Prop} {f g : α → Prog Q R β} (h : ∀ a, P a → f a = g a) :
    ∀ {p : Prog Q R α}, Leaves P p → p >>= f = p >>= g
  | .ret a, e => h a e
  | .draw q _, e => congrArg (Prog.draw q) (funext fun b => bind_leaves h (e b))
  | .ask x _, e => congrArg (Prog.ask x) (funext fun b => bind_leaves h (e b))

/-- The notes of the full simulator. -/
def fillNotes (w : World G) (U : Ghost G) (n : Notes G) : Notes G := { n with coins := fillCoins (keys w) U n.coins }
abbrev Ends (G : Setup) (α : Type) := ((α × World G) × State G) × Notes G
def back (owed : Owed G) (U : Ghost G) (r : Ends G α) : Ends G α :=
  (((r.1.1.1, fill owed U.tables r.1.1.2), r.1.2), fillNotes r.1.1.2 U r.2)
/-- The full simulator's step p' is the light step p with its result filled, and p keeps the invariant. -/
def Tracks (owed : Owed G) (K : List (SessionId G)) (p' : Ghost G → OverIdeal (Ends G α)) (p : OverIdeal (Ends G α)) : Prop :=
  (∀ U, p' U = back owed U <$> p) ∧ Leaves (fun r => Sane r.1.1.2 r.2 owed ∧ keys r.1.1.2 = K) p
theorem Tracks.pure (i : Sane w n owed) (y : α) (s : State G) :
    Tracks owed (keys w) (fun U => pure (((y, fill owed U.tables w), s), fillNotes w U n)) (pure (((y, w), s), n)) := ⟨fun _ => rfl, i, rfl⟩
theorem Tracks.of_eq {K} {p' q' : Ghost G → OverIdeal (Ends G α)} {p q} (h : Tracks owed K q' q) (e' : ∀ U, p' U = q' U) (e : p = q) :
    Tracks owed K p' p := e ▸ ⟨fun U => (e' U).trans (h.1 U), h.2⟩
theorem Sane.notes (i : Sane w n owed) (e : n'.coins = n.coins)
    (e' : n'.moved.map (fun y => (y.k, y.crew)) = n.moved.map fun y => (y.k, y.crew)) : Sane w n' owed := by
  refine ⟨i.runs, e ▸ i.count, ?_, fun no I y u v => ?_, i.noted⟩
  · have := congrArg List.length e'
    simp only [List.length_map] at this
    exact this.trans i.passed
  · have := congrArg (·[no]?) e'
    simp only [List.getElem?_map, v, Option.map_some] at this
    obtain ⟨x, p, q⟩ := Option.map_eq_some_iff.1 this.symm
    have := i.moved no I x u p
    rwa [show x.k = y.k from congrArg Prod.fst q, show x.crew = y.crew from congrArg Prod.snd q] at this
theorem Framed.tracks {p : Sims G (β × State G)} (hp : Framed p) (i : Sane w n owed) (f : β → α) :
    Tracks owed (keys w) (fun U => (fun r => (((f r.1.1, fill owed U.tables w), r.1.2), r.2)) <$> p (fillNotes w U n))
      ((fun r => (((f r.1.1, w), r.1.2), r.2)) <$> p n) := by
  refine ⟨fun U => ?_, leaves_map (leaves_mono (fun r e => ⟨i.notes e.1 e.2, rfl⟩) (hp n).2)⟩
  show _ <$> p { n with coins := _ } = _
  rw [(hp n).1, Functor.map_map, Functor.map_map]
  exact map_leaves (fun r e => by simp only [back, fillNotes, e.1]) (hp n).2

theorem Sane.seated (i : Sane w n owed) {b : PrepRun G} (m : b ∈ w.runs) : b.party ∈ seats b.transcript.task :=
  let ⟨c, e⟩ := List.mem_iff_getElem?.1 m; (i.runs c b e).seat
theorem index_of {d : Transcript G} {I} (e : d.sid = some I) (m : I ∈ keys w) : ∃ k, w.index d = some k ∧ (keys w)[k]? = some I := by
  obtain ⟨k, u⟩ := Option.isSome_iff_exists.1 (List.isSome_idxOf?.2 m)
  refine ⟨k, by rw [World.index, e]; exact u, ?_⟩
  obtain ⟨l, v, -⟩ := List.idxOf?_eq_some_iff.1 u
  exact (List.getElem?_eq_getElem l).trans (congrArg some v)
theorem Sane.coin (i : Sane w n owed) {k : ℕ} {I} (e : (keys w)[k]? = some I) : ∃ ω, n.coins[k]? = some ω := by
  have := (List.getElem?_eq_some_iff.1 e).1
  rw [keys, List.length_map, List.length_reverse, ← i.count] at this
  exact ⟨_, List.getElem?_eq_getElem this⟩

/-- A run of a frozen world. -/
def frozenRun (w : World G) (F D : Finset (Party G)) (a : PrepRun G) : PrepRun G := letI := Bad.of F
  let named (i : Party G) := if a.transcript.past ≠ [] ∧ (i ∈ D ∨ a.party ∈ D) then some ((w.own a).streams i) else a.own.1.named i
  { a with own := ({ a.own.1 with named := named }, a.own.2) }
theorem peer_frozen [Bad] (F D : Finset (Party G)) (d : Transcript G) (j : Party G) :
    (w.frozen F D).peerRun d j = (w.peerRun d j).map (frozenRun w F D) := List.find?_map ..
theorem frozen_near [Bad] (F D : Finset (Party G)) (V) {a : PrepRun G} (m : a.party ∈ seats a.transcript.task) :
    Near a.transcript.task (((fill owed V w).frozen F D).own (frozenRun (fill owed V w) F D (fillRun owed V a))) ((w.frozen F D).own (frozenRun w F D a)) := by
  refine ⟨fun j hj => ?_, rfl, rfl⟩
  have u := (@own_near G (Bad.of F) owed V w a m).keys j hj
  have v := (own_near owed V w m).keys j hj
  show Option.getD (ite _ _ _) _ = Option.getD (ite _ _ _) _
  by_cases c : a.transcript.past ≠ [] ∧ (j ∈ D ∨ a.party ∈ D)
  · rw [if_pos c, if_pos (by exact c)]; exact u
  · rw [if_neg c, if_neg (by exact c)]; exact v
theorem peer_task [Bad] {d : Transcript G} {j b} (e : w.peerRun d j = some b) : b ∈ w.runs ∧ b.transcript.task = d.task := by
  have p := List.find?_some e
  simp only [decide_eq_true_eq] at p
  obtain ⟨I, u⟩ := Option.isSome_iff_exists.1 p.2.1
  exact ⟨List.mem_of_find?_eq_some e, (rid_task u).symm.trans (rid_task (p.2.2 ▸ u))⟩
theorem frozen_peer [Bad] (i : Sane w n owed) (F D : Finset (Party G)) (V) (d : Transcript G) (j : Party G) {γ : Type} (z : γ) (f : PartyState G → γ)
    (hf : ∀ o o', Near d.task o o' → f o = f o') : (((fill owed V w).frozen F D).peerRun d j).elim z (fun b => f (((fill owed V w).frozen F D).own b)) =
      ((w.frozen F D).peerRun d j).elim z fun b => f ((w.frozen F D).own b) := by
  rw [peer_frozen, peer_frozen, peer_fill]
  cases e : w.peerRun d j with
  | none => rfl
  | some b => exact hf _ _ ((peer_task e).2 ▸ frozen_near F D V (i.seated (peer_task e).1))

theorem opening_eq [Bad] (hG : G.Fit) (i : Sane w n owed) (F D : Finset (Party G)) (V) {a : PrepRun G} {κ : PrepResult G} (ht : a.transcript.task.Ok)
    (o : Outs a.transcript.task κ) (k : ℕ) (ω u : Coins G) :
    Sim.opening ((fill owed V w).frozen F D) (fillRun owed V a) κ k (merge (seats a.transcript.task) ω u) = Sim.opening (w.frozen F D) a κ k ω := by
  have tot : ((fill owed V w).frozen F D).secrets (fillRun owed V a) κ = (w.frozen F D).secrets a κ := by
    have (j : Party G) := frozen_peer i F D V a.transcript j 0 (κ.out j) (o j)
    funext x
    show ite _ _ _ = ite _ _ _
    simp only [show (fillRun owed V a).transcript = a.transcript from rfl, this]
  have others : ((fill owed V w).frozen F D).otherDithers a.transcript = (w.frozen F D).otherDithers a.transcript := by
    funext h c
    exact sum_congr rfl fun j _ => frozen_peer i F D V a.transcript j 0 (·.dither c) fun _ _ e => by rw [e.dith]
  have held (h) {γ : Type} (f : PartyState G → γ) (hf : ∀ o o', Near a.transcript.task o o' → f o = f o') :
      f ((((fill owed V w).frozen F D).peerRun a.transcript h).elim ⟨0, 0, 0⟩ ((fill owed V w).frozen F D).own) =
        f (((w.frozen F D).peerRun a.transcript h).elim ⟨0, 0, 0⟩ (w.frozen F D).own) := by
    have e (W : World G) : f ((W.peerRun a.transcript h).elim ⟨0, 0, 0⟩ W.own) = (W.peerRun a.transcript h).elim (f ⟨0, 0, 0⟩) fun b => f (W.own b) := by
      cases W.peerRun a.transcript h <;> rfl
    rw [e, e]; exact frozen_peer i F D V _ h _ f hf
  have e₁ (h P) := held h (Plan.additiveShare a.transcript.task P h) fun _ _ e => share_eq hG ht e P
  have e₂ (h P) := held h (Plan.roundedShare a.transcript.task P h) fun _ _ e => rounded_eq hG ht e P
  have e₃ : ((fill owed V w).frozen F D).committed = (w.frozen F D).committed := rfl
  have e₄ : (merge (seats a.transcript.task) ω u).u = ω.u := rfl
  unfold Sim.opening
  dsimp only
  rw [tot, show (fillRun owed V a).transcript = a.transcript from rfl, others, e₃, e₄]
  split
  · split
    · rfl
    · next S key K e =>
      have : (if x : S.Nonempty then (merge (seats a.transcript.task) ω u).R (S.min' x) else 0) = if x : S.Nonempty then ω.R (S.min' x) else 0 := by
        split_ifs with x
        · exact if_pos (by rw [e]; exact mem_union_left _ (S.min'_mem x))
        · rfl
      rw [this, e₁, e₂]
    · rfl
  · rfl
theorem opening_leaves [Bad] (w : World G) (a : PrepRun G) (κ : PrepResult G) (k : ℕ) (ω : Coins G) :
    Leaves (fun y => y.k = k ∧ y.crew = a.transcript.task.parties) (Sim.opening w a κ k ω) := by
  unfold Sim.opening
  dsimp only
  split
  · split
    · refine leaves_then (fun _ _ => leaves_then (fun _ _ => leaves_then (fun _ _ => leaves_then (fun _ _ => leaves_then (fun _ _ => ?_)
        (leaves_any _)) (leaves_any _)) (leaves_any _)) (leaves_any _)) (leaves_any _)
      exact ⟨rfl, rfl⟩
    · exact leaves_then (fun _ _ => by exact ⟨rfl, rfl⟩) (leaves_any _)
    · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
theorem added_eq [Bad] {s : Finset (Party G)} {y : Moved G} {j : Party G} (hy : y.crew ⊆ s) (hj : j ∈ s) (ω u : Coins G) (t : Task G) :
    y.added (merge s ω u) t j = y.added ω t j := by
  have : padOver j (y.crew \ G.corrupt) (fun i => ((merge s ω u).π j i, (merge s ω u).π i j)) .online =
      padOver j (y.crew \ G.corrupt) (fun i => (ω.π j i, ω.π i j)) .online :=
    pad_eq (fun i hi => by have := hy (mem_sdiff.1 hi).1; simp only [merge, this, hj, and_self, if_true]) _
  simp only [Moved.added, this, show (merge s ω u).wide j = ω.wide j from if_pos hj]
end MoulinMajority.Adaptive.Light
