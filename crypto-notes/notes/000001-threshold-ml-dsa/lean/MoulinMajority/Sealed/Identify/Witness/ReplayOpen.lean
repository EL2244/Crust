import MoulinMajority.Sealed.Identify.Witness.Beside
import MoulinMajority.Sealed.Identify.Proof.SureEndFacts
/-! # Rounds that open, and a replay that names one party -/
noncomputable section
namespace MoulinMajority.Sealed.Identify
open Classical Finset Function Common Common.Threshold Shared.Games Moulin.Proof
open MoulinMajority.Sealed.Seen (Tables lookup_zip under_under markAt dueAt)
open MoulinMajority.Sessions (Mac pairOf)
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V} {o : Tables G} {B : Cheaters D} {t : Task G} {s S : Finset (Party G)} {w : Party G → Word G}

variable (o B) in
/-- The code reads the value a and changes the log of sums and tags alone. -/
def Reads' (p : Coordinator D α) (a : α) : Prop := ∀ h z, ∃ l, Goes o B p h z a { h with read := l } z
theorem Finds.reads {p : Coordinator D α} {a} (u : Finds o B p a) : Reads' o B p a := fun h z => ⟨h.read, u h z⟩
theorem Reads'.bind {p : Coordinator D α} {f : α → Coordinator D β} {a b} (u : Reads' o B p a) (v : Reads' o B (f a) b) : Reads' o B (p >>= f) b :=
  fun h z => let ⟨_, g₁⟩ := u h z; let ⟨l, g₂⟩ := v _ z; ⟨l, g₁.bind g₂⟩
theorem Reads'.modify (f : Held G → List (Read G)) : Reads' o B (modify fun h => { h with read := f h }) () := fun _ _ => ⟨_, .modify _⟩
theorem Finds.eq {p : Coordinator D α} {a b} (u : Finds o B p a) (e : a = b) : Finds o B p b := e ▸ u
theorem Finds.mapM {γ : Type} {f : γ → Coordinator D α} {v : γ → α} (u : ∀ x, Finds o B (f x) (v x)) (l : List γ) : Finds o B (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (u a).bind (ih.bind (.pure _))
attribute [local irreducible] Goes
variable {K : Party G × Party G → Dig}
variable (o K) in
/-- The bytes m of party j, sealed among s with true tags. -/
def sealedAt (l : Label) (v : Dig) (s : Finset (Party G)) (j : Party G) (hs : List Dig) (m : Bytes) : Word G :=
  .sealed ((others s j).map fun k => markAt o K l j k v, hs, under (o (.inr (.cover l (dueAt o K l v s j) v j))) (List.replicate 48 0 ++ m))
/-- Words with true tags open. -/
theorem words_open {l v} {last : Party G → Prop} {c} {m : Party G → Bytes} {hs : Party G → List Dig} (e : ∀ j ∈ s, w j = sealedAt o K l v s j (hs j) (m j))
    (len : ∀ j ∈ s, (hs j).length = if last j then (others s j).length else 0) :
    Reads' o B (unwrapped l v s S last c w) (.inr fun i => (if i ∈ s then m i else [], total ((others s i).map (markIn s w · i)))) := by
  have sum (i) (mi : i ∈ s) : total ((others s i).map (markIn s w · i)) = dueAt o K l v s i := by
    refine congrArg total (List.map_congr_left fun j u => ?_)
    have q := mem_erase.1 ((mem_sort _).1 u)
    simp only [markIn, e j q.2, sealedAt, Word.closed]
    rw [lookup_zip (l := others s j) _ ((mem_sort _).2 (mem_erase.2 ⟨q.1.symm, mi⟩))]; rfl
  unfold unwrapped
  dsimp only
  rw [if_neg (sorted_none fun j u => by rw [e j u]; exact ⟨⟨_, rfl, by simp, len j u, by simp [under]⟩, nofun, nofun⟩)]
  have none : ({i ∈ s | (if i ∈ s then List.replicate 48 0 ++ m i else []).take 48 ≠ List.replicate 48 0} : Finset (Party G)) = ∅ :=
    filter_eq_empty_iff.2 fun i u => by simp [u]
  refine (Reads'.modify _).bind ((Finds.each (v := fun i => if i ∈ s then List.replicate 48 0 ++ m i else []) fun i => ?_).bind
    ((Finds.each (v := fun _ => []) fun i => ?_).bind ?_)).reads
  · split_ifs with u
    swap; · exact .pure _
    have := (Finds.point (o := o) (B := B) (.cover l (dueAt o K l v s i) v i)).map (under · (Word.closed (w i)).2.2)
    rw [sum i u]
    rwa [show under (o (.inr (.cover l (dueAt o K l v s i) v i))) (Word.closed (w i)).2.2 = List.replicate 48 0 ++ m i by rw [e i u]; exact under_under ..] at this
  · rw [none, if_neg fun u => notMem_empty _ u.1]; exact .pure _
  · simp only [none, filter_empty, sort_empty, ne_eq, not_true, if_false, if_true]
    refine (Finds.pure _).eq (congrArg Sum.inr (funext fun i => ?_))
    split_ifs <;> simp
/-- A sealed round with no seeds opens to the messages b. -/
theorem opens_round {dec : Bytes → Inner G} {r : Record G} {last : Party G → Prop} (nl : ∀ j ∈ s, ¬ last j) {c} {m : Party G → Bytes} {b : Party G → Message G}
    {y : Party G → Party G → Mac} (e : ∀ j ∈ s, w j = sealedAt o K .view r.th s j [] (m j)) (d : ∀ j ∈ s, dec (m j) = (b j, fun _ => none, y j)) :
    Reads' o B (r.opened (fun _ _ _ m => some (dec m)) t s last c w) (.inr fun j => (if j ∈ s then ({ b j with seeds := fun _ => none }, fun _ => none, y j)
      else ({}, fun _ => none, 0), some (total ((others s j).map (markIn s w · j))))) := by
  unfold Record.opened
  refine (words_open e fun j u => by simp [nl j u]).bind ?_
  dsimp only
  rw [if_neg (by simp)]
  refine (Finds.map _ (Finds.each fun j => ?_)).reads
  by_cases u : j ∈ s
  · simp only [u, if_true, Option.getD_some, d j u]
    exact Finds.bind (Finds.each (v := fun _ => none) fun k => .pure _) (by simp only [dite_eq_ite, ite_self]; exact .pure _)
  · simp only [u, if_false]
    exact Finds.bind (Finds.each (v := fun _ => none) fun k => .pure _) (by simp only [dite_eq_ite, ite_self]; exact .pure _)
variable (o t) in
/-- The state on which the coordinator replays party i, from the seeds sd and the run keys ky. -/
def rebuilt (r : Record G) (sd : Party G → Fin 64 → Dig) (ky : Party G → Party G → Dig) (i : Party G) : PartyState G := if i ∈ t.parties then
  ⟨fun j => if j ∈ partners t i then (o (.inr (.streams (ky i j) i j)), o (.inr (.streams (ky i j) j i))) else 0,
    r.log.rounds.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv i).received) 0,
    nth fun k : Fin 64 => if k ∈ places t i then ditherAt i (o (.inr (.dither (sd i k) r.rid r.salt i k))) else 0⟩ else ⟨0, 0, 0⟩
/-- Disclosures that meet their hashes, with equal run keys at both ends, reach the replay. -/
theorem replays {r : Record G} {c h z h' z'} {hs : Party G → List Dig} {sd : Party G → Fin 64 → Dig} {ky : Party G → Party G → Dig}
    (g : Goes o B (give t.parties false c fun _ => .stop) h z w h' z')
    (e : ∀ j ∈ t.parties, w j = sealedAt o K .failed r.rid t.parties j (hs j) (disclosure ((places t j).map (sd j)) ((partners t j).map (ky j))))
    (len : ∀ j ∈ t.parties, (hs j).length = (others t.parties j).length) (sym : ∀ i j, ky i j = ky j i)
    (es : ∀ i ∈ t.parties, r.seeds i = (places t i).map fun k => o (.inr (.bindSeed (sd i k) (r.nonces i) i k)))
    (ek : ∀ i ∈ t.parties, r.keys i = (partners t i).map fun j => o (.inr (.bindKey (ky i j) r.rid (pairOf i j)))) :
    ∃ l sd' ky', Goes o B (r.disclose t c) h z { blamed := t.sortedParties.filter fun i => decide (Sure.differs t r (rebuilt o t r sd ky i) i + 1 < r.log.rounds.length ∧
      ∀ j ∈ t.parties, Sure.differs t r (rebuilt o t r sd ky i) i ≤ Sure.differs t r (rebuilt o t r sd ky j) j) } { h' with read := l, shown := ⟨t, r, sd', ky'⟩ :: h'.shown } z' := by
  obtain ⟨l, g₁⟩ := words_open (B := B) (S := t.parties) (c := c) (last := fun _ => True) e (fun j u => by simp [len j u]) h' z'
  let m (i) := if i ∈ t.parties then disclosure ((places t i).map (sd i)) ((partners t i).map (ky i)) else []
  refine ⟨l, fun i k => piece (m i) ((places t i).idxOf k), fun i j => piece (m i) ((places t i).length + (partners t i).idxOf j), ?_⟩
  have ln (i) : (disclosure ((places t i).map (sd i)) ((partners t i).map (ky i))).length = 64 * ((places t i).length + (partners t i).length) := by
    rw [disclosure, Sure.flat_length]; simp
  unfold Record.disclose
  refine g.bind (g₁.bind ?_)
  have ms {i} : i ∈ t.sortedParties ↔ i ∈ t.parties := mem_sort _
  dsimp only
  rw [if_neg (not_not.2 (List.filter_eq_nil_iff.2 fun i u => by simp [ms.1 u, ln]))]
  have key {i j} (u : i ∈ t.parties) (v : j ∈ partners t i) : piece (if i ∈ t.parties then disclosure ((places t i).map (sd i)) ((partners t i).map (ky i)) else [])
      ((places t i).length + (partners t i).idxOf j) = ky i j := by rw [if_pos u]; exact Sure.piece_key _ _ _ v
  have seed {i k} (u : i ∈ t.parties) (v : k ∈ places t i) : piece (if i ∈ t.parties then disclosure ((places t i).map (sd i)) ((partners t i).map (ky i)) else [])
      ((places t i).idxOf k) = sd i k := by rw [if_pos u]; exact Sure.piece_seed _ _ _ v
  refine (Finds.each (v := fun _ => true) (fun i => ?_) _ _).bind ?_
  · by_cases u : i ∈ t.parties
    swap; · rw [if_neg u]; exact .pure _
    rw [if_pos u]
    refine (Finds.mapM (v := fun k => (o (.inr (.bindSeed (piece (m i) ((places t i).idxOf k)) (r.nonces i) i k)) : Bind)) (fun k => Finds.point (.bindSeed _ _ i k)) _).bind
      ((Finds.mapM (v := fun j => (o (.inr (.bindKey (piece (m i) ((places t i).length + (partners t i).idxOf j)) r.rid (pairOf i j))) : Bind))
        (fun j => Finds.point (.bindKey _ _ _)) _).bind ?_)
    refine (Finds.pure _).eq (decide_eq_true ⟨?_, ?_⟩)
    · rw [es i u]; exact List.map_congr_left fun k v => by rw [seed u v]
    · rw [ek i u]; exact List.map_congr_left fun k v => by rw [key u v]
  rw [if_neg (by
    rintro (u | u)
    · exact u (by simp)
    · refine u (List.filterMap_eq_nil_iff.2 fun ⟨i, j⟩ v => if_neg fun q => q.2.2 ?_)
      obtain ⟨mi, mj⟩ := List.mem_product.1 v
      have p := Sure.mem_partners.1 q.2.1
      rw [key (ms.1 mi) q.2.1, key (ms.1 mj) (Sure.mem_partners.2 ⟨⟨p.1.1.symm, ms.1 mi⟩, p.2.imp_right Or.symm⟩), sym])]
  refine (Goes.modify _).bind ((Finds.each (v := rebuilt o t r sd ky) (fun i => ?_) _ _).bind (((Finds.pure _).eq (by unfold Sure.differs; congr!)) _ _))
  by_cases u : i ∈ t.parties
  swap; · rw [if_neg u]; exact (Finds.pure _).eq (if_neg u).symm
  rw [if_pos u]
  refine Finds.eq ?_ (if_pos u).symm
  refine (Finds.each fun j => ?_).bind ((Finds.each fun k => ?_).bind (.pure _))
  · by_cases v : j ∈ partners t i
    · rw [if_pos v, if_pos v, key u v]; exact (Finds.point (.streams _ i j)).bind ((Finds.point (.streams _ j i)).bind (.pure _))
    · rw [if_neg v, if_neg v]; exact .pure _
  · by_cases v : k ∈ places t i
    · rw [if_pos v, if_pos v, seed u v]; exact (Finds.point (.dither _ r.rid r.salt i k)).map (ditherAt i)
    · rw [if_neg v, if_neg v]; exact .pure _
/-- The first difference after three rounds. -/
theorem differs_three {r : Record G} {i x s₁ s₂ s₃ k₁ k₂ k₃ y₁ y₂ y₃} (er : r.log.rounds = [y₁, y₂, y₃]) (e₁ : t.plan.party t i = .send s₁ k₁)
    (e₂ : k₁ y₁.2.broadcast y₁.2.broadcast.list = .send s₂ k₂) (e₃ : k₂ y₂.2.broadcast y₂.2.broadcast.list = .send s₃ k₃) (u : s₂.body x = y₂.1 i) :
    Sure.differs t r x i = if s₃.body x = y₃.1 i then 2 else 1 := by
  rw [Sure.differs, e₁, er]
  simp only [List.map_cons, replayed, e₂, e₃, List.zipWith_cons_cons, List.tail_cons]
  split_ifs with v <;> simp [u, v, List.findIdx_cons]
end MoulinMajority.Sealed.Identify
