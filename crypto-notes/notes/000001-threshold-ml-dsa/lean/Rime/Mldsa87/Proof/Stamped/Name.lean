import Common.OracleGames.Proof.ReprogramWhole
import Rime.Mldsa87.Proof.Stamped.OpenOver
import Rime.Proof.Functions
open Common.Hop Common.Reprogram Common.SmallRange
noncomputable section
namespace Rime.Mldsa87.Share.Name
open Classical Common Rime.Mldsa87.Share.Hop
open Function hiding eval
open Shared.Games Shared.GamesRime
variable {ρ : Row} {W : World ρ.n} {Zb Y : Type} {Vb : Zb → Type}
abbrev X (W : World ρ.n) := Fin W.qC × Bytes
abbrev Pairs : X W → Type := fun _ => B 55 × B 9
def headed (h : B 55) (o : Out) : Out := fun i => if e : i.val < 55 then h ⟨i, e⟩ else o i
def joined (n : Fin W.qC) (a : B 55 × B 9) (o : Out) : Out := headed a.1 (renamed o (Box.tag n + a.2))
theorem take_headed (h : B 55) (o : Out) : B.take 55 (headed h o) = h := funext fun i => by
  have := i.2
  simp only [B.take, B.slice, headed, Nat.zero_add]; rw [dif_pos (by omega), dif_pos this]
theorem renamed_headed (h : B 55) (o : Out) (t : B 9) : renamed (headed h o) t = headed h (renamed o t) := funext fun i => by
  simp only [renamed, headed]; split_ifs <;> first | rfl | omega
theorem unif_swap {A O : Type} [Fintype A] [Nonempty A] [Fintype O] [Nonempty O] (comb : A × O → O) (part : O → A)
    (h : Involutive fun x : A × O => (part x.2, comb x)) : ((unif A).bind fun a => (unif O).map (a, ·)).map comb = unif O := by
  have a : (unif (A × O)).bind PMF.pure = (unif A).bind fun a => (unif O).map (a, ·) := Reprogram.unif_prod _
  have b : (unif (A × O)).map Prod.snd = unif O := (Reprogram.unif_prod (PMF.pure ∘ Prod.snd)).trans (by simp)
  rw [← a, PMF.bind_pure, ← b]
  conv => rhs; rw [← unif_map_invol h, PMF.map_comp]
  rfl
theorem unif_headed : ((unif (B 55)).bind fun a => (unif Out).map (a, ·)).map (fun x => headed x.1 x.2) = unif Out :=
  unif_swap _ (B.take 55) fun x => Prod.ext (take_headed ..) (funext fun i => by
    simp only [headed, B.take, B.slice, Nat.zero_add]; split_ifs <;> first | rfl | omega)
theorem unif_joined (n : Fin W.qC) :
    ((unif (B 55 × B 9)).bind fun a => (unif Out).map (a, ·)).map (fun x => joined n x.1 x.2) = unif Out :=
  unif_swap _ (fun o => (B.take 55 o, B.slice 55 9 o - Box.tag n)) fun x => by
    refine Prod.ext (Prod.ext (take_headed ..) (funext fun i => ?_)) (funext fun i => ?_)
    · have := i.2
      simp only [joined, headed, renamed, B.slice, Pi.sub_apply]
      rw [dif_pos (by omega), dif_neg (by simp), dif_pos (by omega)]
      simp
    · simp only [joined, headed, renamed, B.take, B.slice, Nat.zero_add, add_sub_cancel]
      split_ifs with h h' <;> first | rfl | omega | exact congrArg x.2 (Fin.ext (by simp only; omega))

def lifted : (z : Low ρ W) → Prog (X W ⊕ Low ρ W) (Two Pairs Low.Ans) z.Ans
  | .mu n y => .ask (.inl (n, y)) fun a => .ask (.inr (.mu n (1 :: y))) fun o => .ret (joined n a o)
  | z => call (R := Two Pairs Low.Ans) (.inr z)
def naming : Sim ρ W (Two (Pairs (W := W)) (Low.Ans (ρ := ρ) (W := W))) := onto lifted (fun n _ => lifted (.dig n)) summed true false
def table (G : Table ρ W) (a : X W → B 55 × B 9) : Table ρ W
  | .mu n y => joined n (a (n, y)) (G (.mu n (1 :: y)))
  | z => G z
theorem answered (G : (z : Low ρ W ⊕ Zb) → Two Low.Ans Vb z) (k : (x : X W) → Prog Zb Vb (Pairs x)) (n : ∀ x, NoDraw (k x)) :
    Answers (fun y t => fixed G (Common.Hop.under Low.Ans (fun x (u : Unit) => (·, u) <$> k x) y t)) lifted ()
      (table (fun z => G (.inl z)) fun x => eval (fun z => G (.inr z)) (k x)) := fun z => by
  have side (z : Low ρ W) : lawWith (fun y t => fixed G (Common.Hop.under Low.Ans (fun x (u : Unit) => (·, u) <$> k x) y t))
      (call (R := Two Pairs Low.Ans) (.inr z)) () = .pure (G (.inl z), ()) := PMF.pure_bind ..
  cases z <;> try exact side _
  simp only [lifted, lawWith, Common.Hop.under, second, fixed_via fun z => noDraw_call (Sum.inr z), fixed_eval _ (noDraw_map _ (n _)),
    fixed, PMF.pure_bind, eval_map, eval_call]
  rfl

def split : Low ρ W → Low ρ W ⊕ X W | .mu n y => .inr (n, y) | z => .inl z
def merge (comb : Fin W.qC → Y × Out → Out) : (z : Low ρ W) → Two Low.Ans (fun _ : X W => Y × Out) (split z) → z.Ans
  | .mu n _, v => comb n v
  | .s _, v | .f _, v | .tok _, v | .pad .., v | .mk .., v | .dig _, v | .ct .., v | .digits .., v | .offset .., v | .gm _, v => v
theorem split_inj : Injective (split (ρ := ρ) (W := W)) := fun a b h => by
  cases a <;> cases b <;> simp only [split, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    first | exact h | rw [h.1, h.2]
abbrev Wide (ρ : Row) (W : World ρ.n) (Y : Type) := Two (Low.Ans (ρ := ρ) (W := W)) (Two (fun _ : X W => Y) fun _ : X W => Out)
theorem reads_congr {g g' : Table ρ W} (s : ∀ x, g (.s x) = g' (.s x)) (pad : ∀ a b c, g (.pad a b c) = g' (.pad a b c))
    (ct : ∀ a b, g (.ct a b) = g' (.ct a b)) (dg : ∀ a b c, g (.digits a b c) = g' (.digits a b c))
    (off : ∀ a b c, g (.offset a b c) = g' (.offset a b c)) (b x) : eval g (reads call true true b x) = eval g' (reads call true true b x) := by
  cases x <;> simp only [reads] <;> try exact s _
  · cases b.cells _ with
    | some v => rfl
    | none =>
      simp only [Option.elim, eval_bind, eval_call, eval_map, if_true]
      rw [Prod.mk.injEq]
      exact ⟨congrArg (fun v : Dig × Dig => v.1) (s _), (pad ..).trans (congrArg (fun v : Dig × Dig => g' (.pad _ _ v.1)) (s _))⟩
  · cases b.stamps _; exacts [s _, rfl]
  all_goals (cases b.under _ <;> first | exact s _ | exact ct .. | exact dg .. | exact off ..)
variable (C' : PieceSet (Gs ρ W)) (A : Player ρ W)
theorem through (T : Tools) (named : Bool) [Fintype Y] [Nonempty Y] [∀ z, Countable (Vb z)] (comb : Fin W.qC → Y × Out → Out)
    (law : ∀ n, ((unif Y).bind fun a => (unif Out).map (a, ·)).map (comb n) = unif Out) (ν : (z : Zb) → PMF (Vb z))
    (k : (x : X W) → Prog Zb Vb (Pairs x)) (n : ∀ x, NoDraw (k x)) (e : Low ρ W ⊕ X W ⊕ X W → Low ρ W ⊕ Zb)
    (m : ∀ z, Two Low.Ans Vb (e z) → Wide ρ W Y z) (he : Injective e)
    (hm : ∀ z, (laws (Low.law true) ν (e z)).map (m z) = laws (Low.law true) (laws (fun _ => unif Y) fun _ => unif Out) z)
    (same : ∀ G : (z : Low ρ W ⊕ Zb) → Two Low.Ans Vb z,
      let g : Table ρ W := fun z => merge comb z (eval (fun c => m c (G (e c))) (halved (split z)))
      let gl := table (fun z => G (.inl z)) fun x => eval (fun z => G (.inr z)) (k x)
      (∀ x, gl (.s x) = g (.s x)) ∧ (∀ a b c, gl (.pad a b c) = g (.pad a b c)) ∧ (∀ a b, gl (.ct a b) = g (.ct a b)) ∧
      (∀ a b c, gl (.digits a b c) = g (.digits a b c)) ∧ (∀ a b c, gl (.offset a b c) = g (.offset a b c)) ∧
      (∀ a, gl (.tok a) = g (.tok a)) ∧ (∀ a, gl (.dig a) = g (.dig a)) ∧
      ∀ b y, eval gl (hashes call true false b y) = eval g (hashes call true named b y)) :
    (Common.Hop.box ν () (fun x u => (·, u) <$> k x) fun _ => True).chance ((relay C' true true naming).run A) =
      (stored C' true (active named) true).chance A := by
  have : ∀ z, Countable (Two (Low.Ans (ρ := ρ) (W := W)) Vb z) := fun z => by cases z <;> infer_instance
  rw [chance_box, chance_stored,
    ← T.tables.1 _ _ _ _ _ _ (laws (Low.law true) fun _ => (unif Y).bind fun a => (unif Out).map (a, ·)) split (merge comb) _ split_inj
      (fun z => by cases z <;> first | exact PMF.map_id _ | exact law _),
    ← T.tables.2.2.1, ← T.tables.1 _ _ _ _ _ _ _ e m _ he hm]
  refine congrArg _ (lazy_of_fixed _ fun G => ?_)
  obtain ⟨s, pad, ct, dg, off, tok, dig, f⟩ := same G
  rw [fixed_served, fixed_via fun z => noDraw_map _ (noDraw_call _), fixed_via (r := halved) fun z => by
    cases z <;> [exact fun _ => trivial; exact fun _ _ => trivial], fixed_via fun z => noDraw_map _ (noDraw_call _), fixed_still]
  simp only [eval_map, eval_call]
  refine worth_view C' (fun _ => ()) _ (fun _ => answered G k n) (fun b x => ?_) f (fun _ => pad) (fun _ => tok) (fun _ P _ d => ?_) A
  · exact reads_congr s pad ct dg off b x
  · rw [answered G k n, d, dig]
def plain : Low ρ W ⊕ X W ⊕ X W → Low ρ W ⊕ X W
  | .inl (.mu n y) => .inl (.mu n (0 :: y)) | .inl z => .inl z | .inr (.inl x) => .inr x | .inr (.inr x) => .inl (.mu x.1 (1 :: x.2))
def named : Low ρ W ⊕ X W ⊕ X W → Low ρ W ⊕ X W ⊕ Unit × B 55
  | .inl (.mu n y) => .inl (.mu n (0 :: y)) | .inl (.gm h) => .inr (.inr ((), h)) | .inl z => .inl z
  | .inr (.inl x) => .inr (.inl x) | .inr (.inr x) => .inl (.mu x.1 (1 :: x.2))
theorem plain_inj : Injective (plain (ρ := ρ) (W := W)) := by
  rintro (a | ⟨a, a'⟩ | ⟨a, a'⟩) (b | ⟨b, b'⟩ | ⟨b, b'⟩) h <;> (try cases a) <;> (try cases b) <;>
    simp only [plain, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, Low.mu.injEq, List.cons.injEq, true_and, zero_ne_one,
      one_ne_zero, false_and, and_false] at h <;> first | rfl | rw [h] | rw [h.1, h.2]
theorem named_inj : Injective (named (ρ := ρ) (W := W)) := by
  rintro (a | ⟨a, a'⟩ | ⟨a, a'⟩) (b | ⟨b, b'⟩ | ⟨b, b'⟩) h <;> (try cases a) <;> (try cases b) <;>
    simp only [named, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq, Low.mu.injEq, List.cons.injEq, true_and, zero_ne_one,
      one_ne_zero, false_and, and_false] at h <;> first | rfl | rw [h] | rw [h.1, h.2]
theorem _root_.Rime.Mldsa87.Share.names (T : Tools) (K : Kit.All) : Names := fun ρ W C' A _ w N hw hN => by
  have side (k) (z : Low ρ W) : Weigh (fun _ => true) k (call (R := Two (Pairs (W := W)) Low.Ans) (.inr z)) 1 := weigh_side z le_rfl
  have one (k) (z : Low ρ W) : Weigh (fun _ => true) k (lifted z) (profile k) := by
    cases z <;> first | exact weigh_side _ (by unfold profile; omega) | skip
    exact ⟨rfl, by unfold profile; omega, fun _ => ⟨by unfold profile; omega, fun _ => trivial⟩⟩
  have few (z : Low ρ W) : Law.Calls (onBelow fun _ => true) (lifted z) 1 := by
    cases z <;> first | exact calls_one _ | exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩
  have h := K.parts (X W) Unit (B 55) (fun _ => B 9) (fun _ => ()) ((relay C' true true naming).run A) _ (2 ^ 440) false
    (Nat.two_pow_pos _) (card_bytes 55).ge (relay_more C' true true naming A
      (fun b x k => weigh_reads (one k) (fun _ _ _ => side k _) (fun _ _ _ => side k _) _ b x) (fun b y k => weigh_hashes (one k) _ b y)
      (few_over few (fun _ _ => few _) (fun _ _ _ _ _ _ => calls_summed ..) _ _) T hN K hw)
  have e0 := through C' A T false (fun n x => joined n x.1 x.2) unif_joined (fun _ => unif (B 55 × B 9)) call noDraw_call plain
    (fun | .inl (.mu ..), v | .inl (.s _), v | .inl (.f _), v | .inl (.tok _), v | .inl (.pad ..), v | .inl (.mk ..), v
         | .inl (.dig _), v | .inl (.ct ..), v | .inl (.digits ..), v | .inl (.offset ..), v | .inl (.gm _), v
         | .inr (.inl _), v | .inr (.inr _), v => v) plain_inj
    (by rintro (z | _ | _) <;> (try cases z) <;> exact PMF.map_id _) fun G =>
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun b y => by
      unfold hashes; cases b.over y <;> rfl⟩
  have : ∀ z, Countable (Cell (X W) (B 55) (fun _ : Unit => B 9) z) := fun z => by cases z <;> infer_instance
  have e1 := through C' A T true (Vb := Cell (X W) (B 55) fun _ : Unit => B 9) (fun _ x => headed x.1 x.2) (fun _ => unif_headed)
    (fun | .inl _ => unif (B 55) | .inr _ => unif (B 9)) (factored fun _ => ()) (fun _ _ _ => trivial) named
    (fun | .inl (.mu ..), v | .inl (.s _), v | .inl (.f _), v | .inl (.tok _), v | .inl (.pad ..), v | .inl (.mk ..), v
         | .inl (.dig _), v | .inl (.ct ..), v | .inl (.digits ..), v | .inl (.offset ..), v | .inl (.gm _), v
         | .inr (.inl _), v | .inr (.inr _), v => v) named_inj
    (by rintro (z | _ | _) <;> (try cases z) <;> exact PMF.map_id _) fun G =>
    ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun b y => by
      unfold hashes
      cases b.over y with
      | none => rfl
      | some P =>
        show joined _ _ _ = renamed (headed _ _) (_ + G (.inr (.inr ((), B.take 55 (headed _ _)))))
        rw [take_headed, renamed_headed]; rfl⟩
  have f0 : (factoring (B 55) (fun _ : Unit => B 9) (fun _ : X W => ()) false).chance ((relay C' true true naming).run A) = _ := e0
  have f1 : (factoring (B 55) (fun _ : Unit => B 9) (fun _ : X W => ()) true).chance ((relay C' true true naming).run A) =
      (stored C' true (active true) true).chance A := by
    refine Eq.trans ?_ e1
    simp only [factoring]
    congr 2
    funext z; cases z <;> rfl
  simp only [More.under, profile, max_self, zero_add, one_mul, Bool.not_false, f0, f1, Nat.reduceAdd] at h
  exact h
end Rime.Mldsa87.Share.Name
