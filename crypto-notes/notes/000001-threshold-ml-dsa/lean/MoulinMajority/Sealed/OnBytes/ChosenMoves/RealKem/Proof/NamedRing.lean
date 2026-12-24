import MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Proof.NamedBox
import MoulinMajority.Sealed.OnBytes.Proof.TablesDrawBox
/-! # With uniform keys, the secret of a challenge is a name that is drawn when it is read -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Secrets
open Common hiding put put_self put_ne
open Classical Function Common.Threshold Common.Hop MoulinMajority.Linking.Guess
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves Coins
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open scoped ENNReal
open MoulinMajority.Sealed.OnBytes.ChosenMoves.Halves (ask_same fill_same both_two avg_xor)
variable {G : Setup} {α β : Type} {K : MoulinMajority.Kem}

def placed : RingAt G → (Oracle G ⊕ Own G) ⊕ KeyCell G
  | .inl (.inl (.inr (.half k a b h))) => .inr (.base k (a, b, h))
  | .inl z => .inl z
  | .inr e => e.elim
def placedAs : (z : RingAt G) → Inside G (placed z) → RingAns G z
  | .inl (.inl (.inr x)) => match x with | .half .. | .source _ | .pad .. | .coins .. | .wide _ | .context .. | .cohort .. => fun y => y
  | .inl (.inl (.inl _)) | .inl (.inr _) => fun y => y
  | .inr e => e.elim
def inward (z : RingAt G) : Insides G (RingAns G z) := placedAs z <$> call (placed z)
theorem lazy_inward (p : Rings G Bool) : lazy (insideLaw G) (p.via inward) (fun _ => none) = lazy (ringLaw G) p fun _ => none :=
  tools.tables.1 _ _ _ _ _ (ringLaw G) (insideLaw G) placed placedAs p (fun z z' e => by
    rcases z with ((z | (_ | _ | _ | _ | _ | _)) | z) | ⟨⟨⟩⟩ <;> rcases z' with ((z' | (_ | _ | _ | _ | _ | _)) | z') | ⟨⟨⟩⟩ <;> cases e <;> rfl) fun z => by
    rcases z with ((z | (_ | _ | _ | _ | _ | _)) | z) | ⟨⟨⟩⟩ <;> exact PMF.map_id _
def trueHalf (K : MoulinMajority.Kem) (s : Ringed G) (x : Rest G) : Insides G Dig := baseIn (secretAt K s (owner x).1 (owner x).2) x
theorem ring_plain {m own named} (s : Ringed G) (x : Prim G) (n : x.sends = false) :
    (ringHost K named m own x s).via inward = (·, s) <$> plainOn sideIn baseIn (trueHalf K s) named x := by
  cases x with
  | send => cases n
  | more x => cases x <;> rfl
  | half => rw [ring_half]; rfl
  | eval h u =>
    cases h with
    | none => rcases u with (_ | _ | _) | _ <;> rfl
    | some h => cases named; exacts [by rw [ring_open]; rcases u with (_ | _ | _) | _ <;> rfl, by rcases u with (_ | _ | _) | _ <;> rfl]
  | _ => rfl
def NoName : (Oracle G ⊕ Own G) ⊕ KeyCell G → Prop | .inr (.name _) => False | _ => True
/-- The names on the right are the keys of the first challenges on the left. -/
structure Drawn (s : Ringed G) (t : St G) (T T' : Tab (Inside G)) : Prop where
  same : ∀ z, NoName z → T z = T' z
  seed : t.1.seed = mixed s.2.1 s.1.seed
  sent : t.1.sent = s.1.sent
  name : ∀ j c, (s.2.2.find? fun y => y.1 = j ∧ y.2.1 = List.ofFn c).map (·.2.2) = (T' (.inr (.name (j, c)))).map fun n : Short => List.ofFn n
  mem : ∀ y, y ∈ t.2 ↔ T' (.inr (.name y)) ≠ none
  honest : ∀ y ∈ t.2, y.1 ∉ G.corrupt
variable {s : Ringed G} {t : St G} {T T' : Tab (Inside G)}
theorem Drawn.more (h : Drawn s t T T') {z} (p : NoName z) (v) : Drawn s t (put T z v) (put T' z v) := by
  have n (y) : put T' z v (.inr (.name y)) = T' (.inr (.name y)) := put_ne _ _ fun e => by subst e; exact p
  refine ⟨fun y u => ?_, h.seed, h.sent, fun j c => by rw [n]; exact h.name j c, fun y => by rw [n]; exact h.mem y, h.honest⟩
  by_cases c : y = z
  · subst c; rw [put_self, put_self]
  · rw [put_ne _ _ c, put_ne _ _ c]; exact h.same y u
theorem Drawn.ask (h : Drawn s t T T') {z} (p : NoName z) {k k' : Inside G z → Insides G Bool}
    (next : ∀ y T T', Drawn s t T T' → L (k y) T = L (k' y) T') : L (.ask z k) T = L (.ask z k') T' :=
  OnBytes.Many.both_eq (ν := insideLaw G) (ν' := insideLaw G) id (PMF.map_id _) (Option.map_id'.trans (h.same z p)) fun v => next v _ _ (h.more p v)
theorem Drawn.half (h : Drawn s t T T') (x : Rest G) {k k' : Dig → Insides G Bool} (next : ∀ y T T', Drawn s t T T' → L (k y) T = L (k' y) T') :
    L (trueHalf K s x >>= k) T = L (halfOn K baseIn (hidIn false) t x >>= k') T' := by
  have nm := h.name (owner x).1 (owner x).2
  unfold halfOn trueHalf secretAt
  by_cases u : owner x ∈ t.2
  · obtain ⟨n, e⟩ := Option.ne_none_iff_exists'.1 ((h.mem _).1 u)
    rw [if_pos u, if_neg (h.honest _ u), nm, e, Option.map_some, Option.getD_some, getD_ofFn]
    exact (h.ask (z := .inr (.base n x)) trivial next).trans (congrArg (fun q : PMF Bool => q true) (lazy_ask_some (ν := insideLaw G) (z := Sum.inr (Hop.Keyed.Cell.name (owner x)))
      (fun n => .ask (.inr (.base n x)) k') e).symm)
  · have e : T' (.inr (.name (owner x))) = none := by_contra fun c => u ((h.mem _).2 c)
    rw [if_neg u, h.seed, mixed]
    split_ifs with c
    · exact h.ask (z := .inr (.base _ x)) trivial next
    · rw [nm, e, Option.map_none, Option.getD_none, getD_ofFn]; exact h.ask (z := .inr (.base _ x)) trivial next
theorem Drawn.plain (h : Drawn s t T T') (named) (x : Prim G) {k k' : x.Ans → Insides G Bool} (next : ∀ y T T', Drawn s t T T' → L (k y) T = L (k' y) T') :
    L (plainOn sideIn baseIn (trueHalf K s) named x >>= k) T = L (plainOn sideIn baseIn (halfOn K baseIn (hidIn false) t) named x >>= k') T' := by
  cases x with
  | more x => cases x <;> first | exact h.ask (z := .inr (.base _ _)) trivial next | exact h.ask (z := .inl _) trivial next
  | send | encaps | reveal => exact next _ _ _ h
  | half => exact h.half _ next
  | eval o u R =>
    have last (y : Dig) (T T') (h : Drawn s t T T') : L (u.read (fun x => sideIn (.inl (.inl (.inr x)))) (fun x => sideIn (.inl (.inr x))) y o R >>= k) T =
        L (u.read (fun x => sideIn (.inl (.inl (.inr x)))) (fun x => sideIn (.inl (.inr x))) y o R >>= k') T' := by rcases u with (_ | _ | _) | _ <;> exact h.ask (z := .inl _) trivial next
    cases o with
    | none => exact h.ask (z := .inl _) trivial last
    | some o =>
      cases named
      · simp only [plainOn, keyOn, Bool.false_eq_true, if_false, LawfulMonad.bind_assoc]
        exact h.half _ fun a _ _ h => h.half _ fun b _ _ h => last _ _ _ h
      · exact h.ask (z := .inl _) trivial last
  | _ => exact h.ask (z := .inl _) trivial next
theorem find_snoc (z : Sized K) (l : List (Party G × Bytes × Bytes)) (j : Party G) (d y w) (j' : Party G) (c : Ct) :
    ((l ++ [(j, (K.enc (K.gen d).1 y).1, w)]).find? fun x => x.1 = j' ∧ x.2.1 = List.ofFn c).map (·.2.2) =
      ((l.find? fun x => x.1 = j' ∧ x.2.1 = List.ofFn c).map (·.2.2)).or (if (j', c) = (j, (encaps K (K.gen d).1 y).1) then some w else none) := by
  rw [List.find?_append, Option.map_or]
  congr 1
  split_ifs with e
  · cases e; rw [List.find?_singleton, if_pos (decide_eq_true ⟨rfl, (z.ofFn d y).symm⟩)]; rfl
  · rw [List.find?_singleton, if_neg, Option.map_none]
    intro u
    obtain ⟨rfl, v⟩ : j = j' ∧ (K.enc (K.gen d).1 y).1 = List.ofFn c := of_decide_eq_true u
    exact e (by rw [encaps, v, asCt_ofFn])
theorem drawn_eq (z : Sized K) (m : ℕ) (named : Bool) (p : Prims G Bool) : ∀ n s t T T', Law.Calls Prim.sends p n → s.2.2.length + n ≤ m → Drawn s t T T' →
    L (p.serve (fun x s => (ringHost K named m false x s).via inward) s >>= fun r => pure r.1) T = L (p.serve (flat K false named) t >>= fun r => pure r.1) T' := by
  induction p with
  | ret a => intros; rfl
  | draw q k ih =>
    intro n s t T T' c l h
    refine (lazy_drawn q _ T).trans (Eq.trans ?_ (lazy_drawn q _ T').symm)
    exact le_antisymm (avg_le_avg fun b u => (ih b n s t T T' (c b u) l h).le) (avg_le_avg fun b u => (ih b n s t T T' (c b u) l h).ge)
  | ask x k ih =>
    intro n s t T T' c l h
    show L (((ringHost K named m false x s).via inward >>= _) >>= _) T = L ((flat K false named x t >>= _) >>= _) T'
    rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc]
    by_cases u : x.sends = false
    · rw [ring_plain s x u, show flat K false named x t = (·, t) <$> plainOn sideIn baseIn (halfOn K baseIn (hidIn false) t) named x by cases x <;> first | rfl | cases u]
      simp only [bind_map_left]
      exact h.plain named x fun y T T' h => ih y n s t T T' (by simpa [u] using c.2 y) l h
    cases x with
    | send i w a j =>
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n from c.1)
      simp only [flat, hostOn, sendOn, h.sent]
      cases e : s.1.sent.lookup (i, w, a, j) with
      | some y => rw [ring_again K s e]; exact ih y n s t T T' (c.2 y) (by omega) h
      | none =>
        have sd : t.1.seed j = if j ∈ G.corrupt then s.1.seed j else s.2.1 j := by rw [h.seed]; rfl
        by_cases b : j ∈ G.corrupt
        · rw [ring_corrupt K s e b]; simp only [if_pos b]
          refine (lazy_drawn _ _ T).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (lazy_drawn _ _ T').symm)
          refine ih _ n _ _ T T' (c.2 _) (by simp [Ringed.sent]; omega) ⟨h.same, h.seed, congrArg (List.cons _) h.sent, ?_, ?_, ?_⟩
          all_goals simp only [Ringed.sent, St.sent, if_pos b, List.append_nil]
          exacts [h.name, h.mem, h.honest]
        rw [ring_challenge K s e b (by omega), sd]; simp only [if_neg b]
        refine (lazy_drawn _ _ T).trans ((avg_pair _).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (lazy_drawn _ _ T').symm))
        set ct := (encaps K (K.gen (s.2.1 j)).1 y).1 with hc
        have go (w' : Short) (U) (same : ∀ z, NoName z → T z = U z) (off : ∀ y, y ≠ (j, ct) → U (.inr (.name y)) = T' (.inr (.name y)))
            (at' : U (.inr (.name (j, ct))) = (T' (.inr (.name (j, ct)))).or (some w')) := ih ct n (s.sent (i, w, a, j) ct [(j, (K.enc (K.gen (s.2.1 j)).1 y).1, List.ofFn w')])
            (t.sent (i, w, a, j) ct) T U (c.2 _) (by simp [Ringed.sent]; omega) ⟨same, h.seed, congrArg (List.cons _) h.sent, fun j' c' => by
              rw [Ringed.sent, find_snoc z, h.name]
              split_ifs with q
              · cases q; rw [at']; cases T' (.inr (.name (j, ct))) <;> rfl
              · rw [off _ q, Option.or_none], fun y' => by
              simp only [St.sent, if_neg b, List.mem_append, List.mem_singleton]
              by_cases q : y' = (j, ct)
              · subst q; rw [at']; cases T' (.inr (.name (j, ct))) <;> simp
              · rw [off _ q, ← h.mem]; simp [q], fun y' q => by
              simp only [St.sent, if_neg b, List.mem_append, List.mem_singleton] at q
              exact q.elim (h.honest _) fun q => q ▸ b⟩
        rcases o : T' (.inr (.name (j, ct))) with _ | v
        · refine Eq.trans (congrArg _ (funext fun w' => go w' (put T' (.inr (.name (j, ct))) w') (fun z p => ?_) (fun y q => ?_) ?_)) (fill_true (ν := insideLaw G) _ o)
          · rw [put_ne _ _ fun e => by subst e; exact p]; exact h.same z p
          · exact put_ne _ _ fun e => q (by cases e; rfl)
          · rw [put_self, o]; rfl
        · exact (congrArg _ (funext fun w' => go w' T' h.same (fun _ _ => rfl) (by rw [o]; rfl))).trans (avg_const ..)
    | _ => exact absurd rfl u
theorem ring_early (z : Sized K) {m : ℕ} (named : Bool) {C : View G → Prims G Bool} (c : ∀ y, Law.Calls Prim.sends (C y) m) :
    (ring K G m false).chance ((serving K G named).run C) = (Hop.Keyed.early may fun _ => unif Dig).chance ((toBox K G named).run C) := by
  rw [ring_eq, early_run, ← avg_mixed (opened K false named C)]
  refine congrArg ENNReal.toReal (congrArg _ (funext fun a => congrArg _ (funext fun b => ?_)))
  rw [← lazy_inward, Hop.via_bind, Hop.via_serve]
  exact drawn_eq z m named _ m _ _ _ _ (c _) (by simp) ⟨fun _ _ => rfl, rfl, rfl, fun _ _ => rfl, by simp [begun], by simp [begun]⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.RealKem.Secrets
