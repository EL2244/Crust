import MoulinMajority.Proof.SharpBoxTop
import MoulinHelped.Proof.LinkHideRest
import MoulinHelped.Proof.LinkHpairBase
import MoulinHelped.Proof.LinkJoin
import MoulinHelped.Proof.SharpLayer
import MoulinHelped.Proof.SharpSpreadAll
open Common Common.Hop MoulinMajority.Sharp
noncomputable section
namespace MoulinHelped.Sharp
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss Shared.Gauss.Tool MoulinHelped.Linking
open MoulinHelped.Linking.Hide (Only)
open MoulinMajority.Linking.Hide (Coup)
variable {G : Setup} (k : Kit G)

def mid (late : Bool) : SecGame G := .on νB (begin k)
  (fun x s => (noted k (level k 2) x s).via fun z => (boxed s.1.cts z).via (below late)) fun b s => pure (apart b s)
theorem box_mid {h} (late : Bool) (e : ∀ y, under LA h y () = (·, ()) <$> below late y) (C : Linking.Caller G) :
    (Hop.box (Keyed.Cell.law fun _ => unif Stream) () h fun _ => True).chance ((layer k).run C) = (mid k late).chance C :=
  Hpair.atop (layer k) _ rfl (fun _ _ => (Hpair.serve_const e _).trans (congrArg _ (via_via ..))) (fun _ _ => rfl) C
theorem soon_mid (C : Linking.Caller G) : (soon holds fun _ : Bytes => unif Stream).chance ((layer k).run C) = (mid k false).chance C :=
  box_mid k false (by rintro ((_ | _ | _) | _) <;> rfl) C
def plainCall : (c : Keyed.Call Coins holds) → Unit → Key.Code Coins Ct (fun _ : Bytes => Stream) (KReply c × Unit)
  | .ask n x, s => .ask (.base n x) fun y => .ret (y, s)
  | .eval h x _, s => .ask (.own h x) fun y => .ret (y, s)
  | .show _, s => .ret (Classical.arbitrary Coins, s)
theorem serve_plain (p : Prog _ KReply Bool) : ∀ l, p.serve plainCall () = (fun r => (r.1, ())) <$> p.serve (lastCall holds) l := by
  induction p with
  | ret a => exact fun _ => rfl
  | draw q k ih => exact fun l => congrArg _ (funext fun b => ih b l)
  | ask c k ih =>
    intro l
    rcases c with _ | _ | _
    · exact congrArg (Prog.ask _) (funext fun y => ih y l)
    · exact congrArg (Prog.ask _) (funext fun y => ih y _)
    · exact ih _ l
theorem later_mid (C : Linking.Caller G) : (later holds fun _ : Bytes => unif Stream).chance ((layer k).run C) = (mid k true).chance C := by
  rw [← box_mid k (h := plainCall) true (by rintro ((_ | _ | _) | _) <;> rfl) C, later, Key.box_eq, Key.box_eq, Key.lv, Key.lv,
    serve_plain _ [], lazy_map, Key.avg_map]
def Rel (l : List (Bytes × ℕ)) (s : HiddenStore G × Log) (U : Tab LA) (U' : Tab BA) : Prop :=
  Held l s.1 ∧ Shut.Spread s.1 ∧ Tie (Spot s.1.cts) U U'
variable {k} (sized : ∀ y m, (k.K.enc y m).1.length = 1568)
include sized
theorem held_noted (l) (x : SecretCall G) (s : HiddenStore G × Log) : Leaves (fun r => s.1.cts <+: r.2.1.cts ∧ Sec.sized x r.1 ∧
    (Held l s.1 → Sec.fair l x → Held (Sec.got l x r.1) r.2.1)) (noted k (level k 2) x s) :=
  leaves_bind (held_level s.1 k sized l x) fun _ h => h
theorem stay {Z : Type} {V : Z → Type} (r : (z : Cell ⊕ Names) → Prog Z V (LA z)) (x : SecretCall G) (s : HiddenStore G × Log)
    (d : ¬ Shut.Spread s.1) : Leaves (fun y => ¬ Shut.Spread y.2.1) ((noted k (level k 2) x s).via r) := by
  refine leaves_via r ?_
  rw [← bind_pure (noted k (level k 2) x s)]
  exact leaves_bind (held_noted sized [] x s) fun y h u => d (u.sublist (h.1.sublist.map _))
omit sized in
theorem Rel.next {l'} {s s' : HiddenStore G × Log} {U U'} (p : s.1.cts <+: s'.1.cts) (h : Held l' s'.1) (t : Tie (Spot s.1.cts) U U') :
    ¬ Shut.Spread s'.1 ∨ Rel l' s' U U' := by
  obtain ⟨more, e⟩ := p
  exact or_iff_not_imp_left.2 fun d => ⟨h, not_not.1 d, t.grow (fits (not_not.1 d)) fun z z' a => e ▸ a.grow more⟩
omit sized in
theorem rel_first (x : Party G → Common.Dig) : Rel [] ({ seeds := x }, {}) (fun _ => none) fun _ => none :=
  ⟨⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩, List.nodup_nil, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem one_le {C : Linking.Caller G} (fair : ∀ pk, Fair [] (C pk)) :
    (Game.on νL (begin k) (noted k (level k 1)) fun b s => pure (apart b s)).chance C ≤ (mid k false).chance C := by
  have e : noted k (level k 1) = fun x s => (noted k (level k 2) x s).via opened := by
    funext x s; rw [noted, noted, Hop.via_map, (pal_level s.1 k [] x).eq]
  rw [e]
  refine fair_le (fun s => ¬ Shut.Spread s.1) Rel (.draw fun x => .ret ⟨rfl, rel_first x⟩)
    (fun x l s U U' r f => ?_) (stay sized _) (fun b s d => by simp [apart, d]) (fun _ _ h => h) fair
  have only := ((pal_level s.1 k l x).only ⟨r.1.1, f⟩).map fun r => (r.1, r.2, s.2.note k s.1 x r.1)
  refine (((Par.via par_soon only).coup (fits r.2.1) U U' r.2.2).leaves (leaves_via _ (held_noted sized l x s))).mono ?_
  rintro y U _ U' ⟨⟨a, b, c⟩, rfl, t⟩
  exact ⟨rfl, b, Rel.next a (c r.1 f) t⟩
theorem le_two {C : Linking.Caller G} (fair : ∀ pk, Fair [] (C pk)) : (mid k true).chance C ≤ (lvl k 2).chance C := by
  refine fair_le (fun s => ¬ Shut.Spread s.1) (fun l s U' U => Rel l s U U')
    (.draw fun x => .ret ⟨rfl, rel_first x⟩)
    (fun x l s U' U r f => ?_) (fun x s => stay sized _ x s) (fun b s d => by simp [apart, d])
    (fun _ _ h => (Bool.and_eq_true _ _ ▸ h).1) fair
  have only := ((pal_level s.1 k l x).only ⟨r.1.1, f⟩).map fun r => (r.1, r.2, s.2.note k s.1 x r.1)
  have par := (Par.via par_later only).flip
  rw [via_self] at par
  refine ((par.coup (fits r.2.1).flip U' U r.2.2.flip).leaves' (held_noted sized l x s)).mono ?_
  rintro y U' _ U ⟨⟨a, b, c⟩, rfl, t⟩
  exact ⟨rfl, b, Rel.next a (c r.1 f) t.flip⟩
end MoulinHelped.Sharp
namespace MoulinHelped.Linking
open Classical Shared.Games Common Shared.Gauss Shared.Gauss.Tool MoulinHelped.Sharp
theorem hideKemSharp : HideKemSharp := fun G k C v N n sized fair hv hN hn => by
  have : Nonempty (layer k).σ := ⟨({ seeds := 0 }, {})⟩
  have near := sharp_atop (N := Coins) (fun _ : Bytes => unif Stream) (b := 2) (fun x => by convert few x) (layer k) (w := 32) (profile k _ fun _ _ => rfl)
    (profile k _ fun _ _ => rfl) (steps k _) (steps k _) hv hN (n := n) (by omega)
  have card : (Fintype.card Coins : ℝ) = 2 ^ 256 := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, show (256 : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
  rw [card, soon_mid, later_mid, Nat.cast_ofNat] at near
  have split := splits _ _ _ _ (lvl k 1) C _ (fun a s => pure (a, s)) (fun y => Log.verdict y.1 y.2) (fun y => apart y.1 y.2)
    (fun y => @decide (¬ Shut.Spread y.2.1) (propDecidable _)) fun y h => by by_cases d : Shut.Spread y.2.1 <;> simp [apart, h, d]
  have first : (lvl k 1).chance C ≤ (mid k false).chance C + (k.m * Finset.card {h | k.host h = h}) ^ 2 * k.K.clash :=
    split.trans (add_le_add (Sharp.one_le sized fair) (distinct G k C))
  have z := chance_nonneg (mid k true) C
  have c : 0 ≤ k.K.clash := ENNReal.toReal_nonneg
  have up := near.mono (le_max_right 0 _) (add_le_add (le_max_right 0 _) le_rfl)
  have p : (0 : ℝ) < 2 ^ 256 := pow_pos zero_lt_two _
  have two := le_two sized fair
  generalize (2 : ℝ) ^ 256 = P at *
  have all := Join.near_trans (Join.near_of_le first) up (mul_nonneg (sq_nonneg _) c) (le_max_left ..)
    (add_nonneg z (add_nonneg (le_max_left ..) (mul_nonneg n.cast_nonneg (div_nonneg zero_le_two p.le))))
  refine all.trans (add_le_add (Real.sqrt_le_sqrt ?_) (zero_add _).le)
  have : (n : ℝ) * (2 / P) = 2 * n / P := by ring
  linarith
end MoulinHelped.Linking
