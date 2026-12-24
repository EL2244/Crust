import MoulinMajority.Sealed.Identify.Proof.FindSplitClean
import MoulinMajority.Sealed.Proof.Eval
/-! # End, and an empty finding -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Split
open Classical Finset Function Common Common.Threshold
open MoulinMajority.Sessions (types Mac pairOf answered)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Find (Good2 BadOf totalsOf RowEvent residues)
open Common.Hop (eval eval_bind eval_pure eval_map eval_each)
variable {fair : Fair D} {t : Task G} {h : Record G} {c : Party G → ℕ} {o : (z : Oracle G) → Oracle.Ans G z}
/-- The secrets meet their hashes, partners hold one key, and no message differs in the replay. -/
structure Replays (o : (z : Oracle G) → Oracle.Ans G z) (d : Shown G) : Prop where
  meets : eval o d.meets
  pairs : ∀ i ∈ d.t.parties, ∀ j ∈ d.t.parties, i < j → j ∈ partners d.t i → d.key i j = d.key j i
  same : ∀ j ∈ d.t.parties, d.h.log.rounds.length ≤ (List.zipWith (fun s y => s.body (eval o (d.own j)) ≠ y.1 j)
    (replayed (d.t.plan.party d.t j) (d.h.log.rounds.map (·.2.broadcast))) d.h.log.rounds).tail.findIdx id + 1
theorem read_list {γ : Type} (k : Oracular fair o) {f : γ → Point G} (g : (x : γ) → (f x).Ans → α) {l : List γ} {l' : List α}
    (u : List.Forall₂ (fun x a => ∃ y, fair (.oracle (.inr (f x))) y ∧ a = g x y) l l') : l' = l.map fun x => g x (o (.inr (f x))) := by
  induction u with
  | nil => rfl
  | cons e _ ih => obtain ⟨y, m, rfl⟩ := e; rw [List.map_cons, ih, k _ _ m]
theorem Keeps.seen (x : Point G) : Keeps fair (Identify.point x : Coordinator D _) fun a => ∃ y, fair (.oracle (.inr x)) y ∧ a = y :=
  (Keeps.point x).mono fun a u => ⟨a, u, rfl⟩
theorem keeps_expand (u rid salt j k) : Keeps fair (expand (D := D) u rid salt j k) fun a => ∀ o, Oracular fair o → a = eval o (ditherRead u rid salt j k) :=
  Keeps.map (Keeps.mono (Keeps.point _) fun _ m _ k => congrArg (ditherAt j) (k _ _ m))
theorem Gives.modify {f : Held G → Held G} {m L} {Q : PUnit → Held G → Trace G → Prop} (u : Q ⟨⟩ (f m) L) :
    Gives fair (_root_.modify f : Coordinator D _) m L Q := u
theorem disclose_rule (m : Held G) (L : Trace G) : Gives fair (h.disclose (D := D) t c) m L fun f m' L' => L' = L ∧ m'.salts = m.salts ∧ Good2 f ∧
    (m'.shown = m.shown ∧ f.Nonempty ∨ ∃ d : Shown G, d.t = t ∧ d.h = h ∧ m'.shown = d :: m.shown ∧ ∀ o, Oracular fair o → ¬ f.Nonempty → Replays o d) := by
  unfold Record.disclose
  refine (keeps_give _ _ _).then fun w m₁ _ s₁ e₁ => (keeps_unwrapped _ _ _ _ _ _).then fun y m₂ u s₂ e₂ => ?_
  rcases y with f | x
  · exact .pure ⟨rfl, s₂.trans s₁, (u f rfl).2, .inl ⟨e₂.trans e₁, (u f rfl).1⟩⟩
  dsimp only
  split_ifs with short
  · exact .pure ⟨rfl, s₂.trans s₁, nofun, .inl ⟨e₂.trans e₁, .inl short⟩⟩
  let seed := fun (i : Party G) (k : Fin 64) => piece (x i).1 ((places t i).idxOf k)
  let key := fun (i j : Party G) => piece (x i).1 ((places t i).length + (partners t i).idxOf j)
  refine Keeps.then (Keeps.each (P := fun i y => ∀ o, Oracular fair o → i ∈ t.parties → y = true →
      (places t i).map (fun k => o (.inr (.bindSeed (seed i k) (h.nonces i) i k))) = h.seeds i ∧
      (partners t i).map (fun j => o (.inr (.bindKey (key i j) h.rid (pairOf i j)))) = h.keys i) fun i => .ite (fun _ => ?_) fun n => .pure fun _ _ m => absurd m n)
    fun bound m₃ ub s₃ e₃ => ?_
  · refine Keeps.bind (Keeps.mapM (fun k => Keeps.seen (.bindSeed (seed i k) (h.nonces i) i k)) _) fun a ua =>
      Keeps.bind (Keeps.mapM (fun j => Keeps.seen (.bindKey (key i j) h.rid (pairOf i j))) _) fun b ub => Keeps.pure ?_
    intro o k _ e
    rw [decide_eq_true_eq, read_list k (f := fun k => .bindSeed (seed i k) (h.nonces i) i k) (fun _ y => y) ua,
      read_list k (f := fun j => .bindKey (key i j) h.rid (pairOf i j)) (fun _ y => y) ub] at e
    exact e
  have s₃' := s₃.trans (s₂.trans s₁); have e₃' := e₃.trans (e₂.trans e₁)
  split_ifs with found
  · refine .pure ⟨rfl, s₃', fun e k => ?_, .inl ⟨e₃', found.elim .inl fun z => .inr (.inl z)⟩⟩
    obtain ⟨y, -, k⟩ := List.mem_filterMap.1 k
    split_ifs at k; cases k; exact card_le_two
  obtain ⟨names, pairs⟩ := not_or.1 found
  rw [ne_eq, not_not, List.filter_eq_nil_iff] at names
  rw [ne_eq, not_not, List.filterMap_eq_nil_iff] at pairs
  let d : Shown G := ⟨t, h, seed, key⟩
  refine Gives.bind (Gives.modify ?_)
  refine Keeps.then (Keeps.each (P := fun i y => ∀ o, Oracular fair o → y = eval o (d.own i)) fun i => ?_) fun own m₄ uo s₄ e₄ => .pure
    ⟨rfl, s₄.trans s₃', nofun, .inr ⟨d, rfl, rfl, by rw [e₄, ← e₃'], fun o k none => ⟨?_, fun i mi j mj lt p => ?_, fun j mj => ?_⟩⟩⟩
  · unfold Shown.own
    refine .ite (fun mi => ?_) fun mi => .pure fun _ _ => by rw [if_neg mi]; rfl
    refine Keeps.bind (Keeps.each (P := fun j y => ∀ o, Oracular fair o → y = if j ∈ partners t i then
        (o (.inr (.streams (key i j) i j)), o (.inr (.streams (key i j) j i))) else 0) fun j => .ite (fun p => ?_) fun p => .pure fun _ _ => (if_neg p).symm) fun u hu => ?_
    · exact Keeps.bind (Keeps.point _) fun a ua => Keeps.bind (Keeps.point _) fun b ub => Keeps.pure fun o k => by rw [if_pos p, k _ _ ua, k _ _ ub]
    refine Keeps.bind (Keeps.each (P := fun n y => ∀ o, Oracular fair o → y = if n ∈ places t i then eval o (ditherRead (seed i n) h.rid h.salt i n) else 0)
      fun n => .ite (fun p => Keeps.mono (keeps_expand _ _ _ _ _) fun a ua o k => by rw [if_pos p, ua o k]) fun p => .pure fun _ _ => (if_neg p).symm) fun e he => Keeps.pure ?_
    intro o k
    rw [if_pos mi, funext fun j => hu j o k, funext fun n => he n o k]
    simp only [eval_bind, eval_each, eval_pure, apply_ite (Hop.eval o), d]
    rfl
  · simp only [Shown.meets, eval_map, eval_each]
    intro i
    split_ifs with mi
    · have := ub i o k mi (by simpa using names i (Find.mem_list.2 mi))
      simp only [eval_bind, eval_pure, MoulinMajority.Sealed.eval_mapM]
      exact this
    · trivial
  · have := pairs (i, j) (List.mem_product.2 ⟨Find.mem_list.2 mi, Find.mem_list.2 mj⟩)
    simp only [ite_eq_right_iff, reduceCtorEq, imp_false, not_and, not_not] at this
    exact this lt p
  · rw [← uo j o k]
    set differs := fun i : Party G => (List.zipWith (fun s y => s.body (own i) ≠ y.1 i) (replayed (t.plan.party t i) (h.log.rounds.map (·.2.broadcast)))
      h.log.rounds).tail.findIdx id
    obtain ⟨i, mi, least⟩ := t.parties.exists_min_image differs ⟨j, mj⟩
    have nil := not_not.1 fun e => none (.inl e)
    rw [List.filter_eq_nil_iff] at nil
    have := nil i (Find.mem_list.2 mi)
    have k' : h.log.rounds.length ≤ differs i + 1 := not_lt.1 fun z => this (by simp only [decide_eq_true_eq]; exact ⟨z, least⟩)
    exact k'.trans (Nat.succ_le_succ (least j mj))
/-- What the union reads. -/
def Good (o : (z : Oracle G) → Oracle.Ans G z) (d : Shown G) : Prop := eval o d.meets ∧ d.t.Batch ∧ Find.Few d.t ∧
  (BadOf d.t (totalsOf d.t fun j => eval o (d.own j)) ∨ ∃ x ∈ d.h.log.rounds[2]?, RowEvent d.t x.2.broadcast (residues d.t fun j => eval o (d.own j)))
theorem Replays.good {d : Shown G} (r : Replays o d) (a : CorruptReply G) (hG : G.Ok) (hb : d.t.Batch) (few : Find.Few d.t) {i} (hi : i ∈ d.t.signers)
    (b : Built d.t d.h.log) (why : Cause d.t i d.h.log) : Good o d := by
  have streams (i) (mi : i ∈ d.t.parties) (j) (p : j ∈ partners d.t i) :
      (eval o (d.own i)).streams j = (o (.inr (.streams (d.key i j) i j)), o (.inr (.streams (d.key i j) j i))) := by
    simp only [Shown.own, if_pos mi, eval_bind, eval_each, eval_pure, if_pos p]; rfl
  refine ⟨r.meets, hb, few, cause_bad a hG hb hi b why (fun j m => ?_) (fun j m => ?_) (fun i mi j s => ?_) r.same⟩
  · simp only [Shown.own, if_pos m, eval_bind, eval_pure]
  · simp only [Shown.own, if_neg m, eval_pure]
  · have mj := mem_of_mem_erase s.1
    have s' : d.t.SharesKeys j i := ⟨mem_erase.2 ⟨(ne_of_mem_erase s.1).symm, mi⟩, s.2.elim (fun e => .inr (.inl e)) fun e => e.elim .inl fun e => .inr (.inr e)⟩
    have e : d.key i j = d.key j i := by
      rcases lt_trichotomy i j with z | z | z
      · exact r.pairs i mi j mj z (mem_partners.2 s)
      · rw [z]
      · exact (r.pairs j mj i mi z (mem_partners.2 s')).symm
    rw [streams i mi j (mem_partners.2 s), streams j mj i (mem_partners.2 s'), e]; rfl
end MoulinMajority.Sealed.Identify.Split
