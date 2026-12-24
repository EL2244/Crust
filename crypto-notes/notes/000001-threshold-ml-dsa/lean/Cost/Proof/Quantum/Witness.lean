import Cost.Witness.Quantum
import Cost.Proof.Quantum.Row
import Quantum.Witness.GroverMat
/-! # The witness with one query, and the controls -/
noncomputable section
namespace Cost.Superposed.Wit
open Classical Common Quantum Val
open Data (code)
abbrev Call := Fin 2 ⊕ Fin 2
abbrev oracles : Call ⊕ ℕ × Val → Bool := Sum.elim Sum.isLeft fun _ => true

/-! ## Calls below -/
theorem call_inj : ∀ x y : Call, code x = code y → x = y
  | .inl _, .inl _, h => congrArg _ (Fin.ext (num.inj (pair.inj h).2))
  | .inr _, .inr _, h => congrArg _ (Fin.ext (num.inj (pair.inj h).2))
  | .inl _, .inr _, h | .inr _, .inl _, h => nomatch num.inj (pair.inj h).1
def down : Val ⊕ ℕ × Val → Low Bit Val
  | .inl v => if h : Codes Call v then code <$> call (R := Two Bit fun _ => Val) (Sum.inl h.choose) else pure (num 0)
  | .inr z => call (R := Two Bit fun _ => Val) (Sum.inr z)
theorem link_eq {c : Code} {v : Val} (x : Call) {k} (e : run env c v = .ask (.inl (code x)) k) :
    link (R' := Bit) env c v = .ask (.inl x) fun r : ZMod 2 => (k (code r)).via down := by
  have h : Codes Call (code x) := ⟨x, rfl⟩
  have e' : h.choose = x := call_inj _ _ h.choose_spec
  refine (congrArg (Prog.via down) e).trans ((congrArg (Prog.bind · _) (dif_pos h)).trans ?_)
  show Prog.bind (code <$> call (R := Two Bit fun _ => Val) (Sum.inl h.choose)) _ = _
  generalize h.choose = y at e'
  subst e'; rfl
theorem bit_size (r : ZMod 2) : (code r).size ≤ 2 := Nat.succ_le_succ (Nat.size_le.2 (ZMod.val_lt r))
theorem law_mem {j : ℕ} {v w : Val} : w ∈ (env.law j v).support ↔ ∃ i : Fin 2, num i = w :=
  (PMF.mem_support_map_iff ..).trans ⟨fun ⟨i, _, e⟩ => ⟨i, e⟩, fun ⟨i, e⟩ => ⟨i, PMF.mem_support_uniformOfFintype i, e⟩⟩
theorem link_masks (x : Call) (s : Val) : ∃ f : ZMod 2 → Val → Val × ℕ, link (R' := Bit) env masks (pair (code x) s) =
    .ask (.inl x) fun r : ZMod 2 => .ask (.inr (1, pair (code x) s)) fun v : Val => .ret (f r v) := by
  have e := link_eq (c := masks) (v := pair (code x) s) x rfl
  exact ⟨_, e⟩
abbrev wrapped (ans : Code) := wrap Unit (ZMod 2) (ZMod 2) Bit Bit env (relay ans) Sum.isLeft ()
/-- The host passes the message on and keeps it. -/
theorem host_message (ans : Code) (s : Val) : (wrapped ans).host (.inr 1) s =
    .ask (.inl (.inr 1)) fun r : ZMod 2 => .ret (decode (code r), code (Sum.inr 1 : Call)) := by
  have e := link_eq (c := (relay ans).host) (v := pair (code (Sum.inr 1 : Call)) s) (.inr 1) rfl
  exact congrArg ((fun r : Val × ℕ => ((decode r.1.fst : ZMod 2), r.1.snd)) <$> ·) e
theorem host_call (ans : Code) (x : Fin 2) (s : Val) : (wrapped ans).host (.inl x) s =
    (fun r => (decode r.1, s)) <$> link (R' := Bit) env ans (pair (code (Sum.inl x : Call)) s) := rfl

/-! ## The witness -/
theorem one_any {B : Type} (i i' : DecidableEq B) : @OfNat.ofNat (Matrix B B ℂ) 1 (@One.toOfNat1 _ (@Matrix.one B ℂ i _ _)) =
    @OfNat.ofNat (Matrix B B ℂ) 1 (@One.toOfNat1 _ (@Matrix.one B ℂ i' _ _)) := by cases Subsingleton.elim i i'; rfl
theorem caps : foe.Caps Sum.isLeft 1 1 1 1 :=
  ⟨Quantum.Wit.mass_first two_pos, fun _ => ⟨Nat.zero_le _, fun _ => ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl,
    Quantum.Wit.signs_keeps.trans (one_any _ _), fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
theorem needs_slot : ¬ foe.Caps Sum.isLeft 1 0 1 1 := fun h => absurd ((h.2 ()).2 0).2.1 (by decide)
theorem hyp : Hyp masks 2 := fun x s hx => ⟨(decode ·.1) <$> link (R' := Bit) env masks (pair (code x) s),
  (plain_map _).2 ((congrArg (Law.Plain oracles · 2) (link_masks x s).choose_spec).mpr
    ⟨hx, two_pos, fun _ => ⟨rfl, one_pos, fun _ => trivial⟩⟩),
  (if_pos hx).trans (Functor.map_map (fun r : Val × ℕ => (decode r.1 : ZMod 2)) (·, s) _).symm⟩
abbrev Ok (s : Val) : Prop := (relay masks).Quick Bit Bit env Sum.isLeft 2 2 (fun _ => 299) s ∧
  Within Bit Bit env 2 (short env Sum.isLeft 2) (relay masks) Sum.isLeft s
theorem within (s : Val) : Within Bit Bit env 2 (short env Sum.isLeft 2) (relay masks) Sum.isLeft s := fun x hx => by
  refine along_map.2 ((congrArg (Along env 2 _ · 0 _) (link_masks x s).choose_spec).mpr fun r _ v _ => ?_)
  have e (z : ℕ × Val) : short env Sum.isLeft 2 (.inr z : Call ⊕ _) = true := decide_eq_true fun w hw => by
    obtain ⟨i, rfl⟩ := law_mem.1 hw
    exact Nat.succ_le_succ (Nat.size_le.2 i.isLt)
  show 0 + (!x.isLeft).toNat + (!short env Sum.isLeft 2 (.inr _ : Call ⊕ _)).toNat = 0
  rw [e, hx]; rfl
theorem quick {s : Val} (hs : s = num 0 ∨ s = code (Sum.inr 1 : Call)) :
    (relay masks).Quick Bit Bit env Sum.isLeft 2 2 (fun _ => 299) s := fun y _ => by
  refine ⟨⟨y, rfl⟩, fun x _ (r : ZMod 2) _ w hw => ?_⟩
  obtain ⟨i, rfl⟩ := law_mem.1 hw
  refine ⟨?_, ⟨((r.val + i : ℕ) : ZMod 2), congrArg num (ZMod.val_natCast ..)⟩,
    Nat.succ_le_succ (Nat.size_le.2 (Nat.mod_lt (r.val + i) two_pos))⟩
  rcases hs with rfl | rfl <;> clear * - <;> decide +kernel +revert
theorem own_marked {γ : Type} {ok : Val → Prop} {f : γ → Prog Call Bit (ZMod 2)} {s n} (hs : ok s)
    (H : ∀ v, (relay masks).Own (ZMod 2) Bit env Sum.isLeft 2 2 ok (f v) s n) : ∀ {p : Prog Call Bit γ},
    Quantum.Live.Marked Sum.isLeft p → (relay masks).Own (ZMod 2) Bit env Sum.isLeft 2 2 ok (p.bind f) s n
  | .ret v, _ => H v
  | .draw .., hp => hp.elim
  | .ask _ _, hp => ⟨hs, (if_pos hp.1).mpr fun r => own_marked hs H (hp.2 r)⟩
theorem costs : (relay masks).Costs Unit (ZMod 2) Bit env Sum.isLeft 2 2 foe.shadow 1 199 Ok := fun _ _ => by
  have start : Ok (num 0) := ⟨quick (.inl rfl), within _⟩
  have later : Ok (code (Sum.inr 1 : Call)) := ⟨quick (.inr rfl), within _⟩
  have rest (s : Val) (n : ℕ) (hs : Ok s) (hn : 5 ≤ n) (ψ) : (relay masks).Own (ZMod 2) Bit env Sum.isLeft 2 2 Ok
      ((.act 1 Quantum.Wit.signs fun x => .ask (.inl x) .ret : Tree (Quantum.Wit.one 2) Call Bit (ZMod 2)).shadow ψ) s n :=
    ⟨hs, fun x _ => ⟨hs, (if_pos rfl).mpr fun a => ⟨hs, by
      have := bit_size a
      exact ⟨by show 1 + (code a).size ≤ n; omega, ⟨a, rfl⟩, by show (code a).size ≤ n - (1 + (code a).size); omega⟩⟩⟩⟩
  refine ⟨?_, ⟨⟨(), rfl⟩, ?_⟩, start, (if_neg Bool.false_ne_true).mpr ⟨⟨.inr 1, rfl⟩, fun _ _ r hr => ?_⟩⟩
  · clear * -; decide +kernel +revert
  · clear * -; decide +kernel +revert
  refine ⟨?_, ⟨⟨r, rfl⟩, hr⟩, own_marked later (fun v => rest _ _ later ?_ _)
    (Quantum.Live.marked_every fun _ => ⟨rfl, fun _ => trivial⟩)⟩
  · clear * -; decide +kernel +revert
  · clear * -; decide +kernel +revert
theorem some_leaf {γ : Type} {P : γ → Prop} : ∀ {p : Prog Call Bit γ}, Leaves P p → ∃ a, P a
  | .ret a, h => ⟨a, h⟩
  | .draw l _, h => some_leaf (h l.support_nonempty.some)
  | .ask _ _, h => some_leaf (h 0)
/-- After the message, the walk stands at the layer with one call counted. -/
theorem at_layer {ok : Val → Prop} {n : ℕ} (h : Lives (ZMod 2) Bit env 2 (fun _ => true) (relay masks) Sum.isLeft foe () ok n) :
    Live env 2 (fun _ => true) ok n (wrapped masks).host (wrapped masks).last (.layer {0} (fun x => .ask (.inl x) .ret)
      (.act 1 Quantum.Wit.signs fun x => .ask (.inl x) .ret) : Tree (Quantum.Wit.one 2) Call Bit (ZMod 2))
      (Quantum.Wit.first 2) (code (Sum.inr 1 : Call)) 1 :=
  (congrArg (Along env 2 _ · 0 _) (host_message masks _)).mp h.2 (0 : ZMod 2) (bit_size 0)
theorem three_calls : ¬ Lives (ZMod 2) Bit env 2 (fun _ => true) (relay masks) Sum.isLeft foe () (fun _ => True) 2 := fun h => by
  obtain ⟨v, hv⟩ := some_leaf (at_layer h).2
  obtain ⟨x, hx⟩ := (born Quantum.Wit.signs (shift (S := Quantum.Wit.one 2) {0} v (Quantum.Wit.first 2))).support_nonempty
  have u := along_map.1 ((congrArg (Along env 2 _ · 1 _) (host_call masks x _)).mp (hv.2 x hx).2)
  have w := (congrArg (Along env 2 _ · 1 _) (link_masks (.inl x) _).choose_spec).mp u (0 : ZMod 2) (bit_size 0) (num 0) (law_mem.2 ⟨0, rfl⟩)
  exact absurd (show 3 ≤ 2 from w.2) (by decide)
theorem witness : Witness := ⟨caps, needs_slot, hyp,
  fun | .inl _ => ⟨⟨(0 : ZMod 2), bit_size 0⟩⟩ | .inr _ => ⟨⟨num 0, law_mem.2 ⟨0, rfl⟩⟩⟩, costs, three_calls, fun h => nomatch (at_layer h).1⟩

/-! ## The controls -/
theorem fails_of {ans : Code} (H : ∀ s k, ¬ Law.Plain oracles (link (R' := Bit) env ans (pair (code (Sum.inl 0 : Call)) s)) k) :
    Fails ans := fun k q d => by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨f, hf, e⟩ := h (.inl 0) (num 0) rfl
    have u : Law.Plain oracles ((wrapped ans).host (.inl 0) (num 0)) k :=
      (congrArg (Law.Plain oracles · k) e).mpr ((plain_map _).2 hf)
    exact H _ k ((plain_map _).1 ((congrArg (Law.Plain oracles · k) (host_call ans 0 _)).mp u))
  · have u := (congrArg (Law.Spends _ · 0 _) (host_message ans _)).mp (caps_after.1 (h.2 ()))
    have v : Law.Plain oracles (Prod.fst <$> (fun r : ZMod 2 × Val => (r.1, r.2)) <$> (fun r => (decode r.1, code (Sum.inr 1 : Call))) <$>
      link (R' := Bit) env ans (pair (code (Sum.inl 0 : Call)) (code (Sum.inr 1 : Call)))) k := (u.2 (0 : ZMod 2)).1 (0 : Fin 2)
    exact H _ k ((plain_map _).1 ((plain_map _).1 ((plain_map _).1 v)))
theorem controls : Controls := ⟨fails_of fun _ _ h => h, fails_of fun s k h => by
  have e := link_eq (c := .comp .ask (.pair (.num 1) (.num 0))) (v := pair (code (Sum.inl 0 : Call)) s) (.inr 0) rfl
  exact Bool.false_ne_true ((congrArg (Law.Plain oracles · k) e).mp h).1⟩
end Cost.Superposed.Wit
