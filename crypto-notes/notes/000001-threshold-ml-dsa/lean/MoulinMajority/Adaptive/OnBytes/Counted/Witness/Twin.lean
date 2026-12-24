import Common.Hops.Proof.Basic
import Common.Threshold.Proof.Average
import MoulinMajority.Adaptive.Counted.Witness.Codes
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
import MoulinMajority.Adaptive.OnBytes.Witness.Won
import MoulinMajority.Proof.ByteApart
/-! # The twin has the chance of the adversary -/
open Common.Hop
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.OnBytes.Witness
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup} {Q Z α σ : Type} {R : Q → Type} {V : Z → Type}

theorem fixed_serve (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) : ∀ (p : Prog Q R α) s,
    fixed g (p.serve h s) = lawWith (fun x s => fixed g (h x s)) p s
  | .ret _, _ => rfl
  | .draw l k, s => congrArg l.bind (funext fun b => fixed_serve g h (k b) s)
  | .ask x k, s => (fixed_bind g (h x s) _).trans (congrArg _ (funext fun r => fixed_serve g h (k r.1) r.2))
variable (k : Kit G) (g : Tab k)
/-- The answers of the game at the table g. -/
def game (x : ByteMove G) (s : St k) : PMF (x.Reply × St k) := fixed g (raise ((Γ k).host x s))
theorem hand_ora (o m) : handler k (.ora o) m = .ask (.inr (.inl (.inr (.inr o)))) fun y => .ret (y, m) := by
  have e (z : Stand G) : (StepCall.move (.online (.ora o))).answer z = .ask o fun y => .ret (y, z) := rfl
  refine (hand_vault k _ m.1.2 m.2).trans ?_
  show _ <$> Prog.bind (_ <$> oraLift k ((StepCall.move (.online (.ora o))).answer _)) _ = _
  erw [e]; rfl
theorem lows_ask (f) (s : Safe G) (r : Ring G) : ∃ (z : _) (v : _ → f.Ans), (Lows k).host (.ask f) (s, r) = .ask (.inr z) fun y => .ret (v y, s, r) := by
  show ∃ (z : _) (v : _ → f.Ans), _ <$> Prog.serve _ (_ <$> s.ask f) r = _
  rcases f with y | ⟨w, y⟩ | ⟨key, w, y⟩ <;> simp only [Safe.ask]
  · exact ⟨_, _, rfl⟩
  all_goals split <;> exact ⟨_, _, rfl⟩
theorem hand_ask (f m) : ∃ (z : _) (v : _ → f.Ans), handler k (.sec (.ask f)) m = .ask (.inr (.inr z)) fun y => .ret (v y, m) := by
  obtain ⟨z, v, e⟩ := lows_ask k f m.2.1 m.2.2
  refine ⟨z, v, (hand_vault k _ m.1.2 m.2).trans ?_⟩
  show _ <$> Prog.bind (_ <$> (right ((Lows k).host (.ask f) (m.2.1, m.2.2)) >>= _)) _ = _
  rw [e]; rfl
theorem game_ora (o s) : game k g (.ora o) s = .pure (oraTab k g o, s) := by
  rw [game, host_serve]
  show fixed g (raise (_ <$> Prog.bind (handler k (.ora o) _) _)) = _
  rw [hand_ora]; rfl
theorem game_prf (key w y s) : ∃ u, game k g (.fn (.prf key w y)) s = .pure (u, s) := by
  obtain ⟨z, v, e⟩ := hand_ask k (.prf key w y) (s.1.2, s.2)
  rw [game, host_serve]
  show ∃ u, fixed g (raise (_ <$> Prog.bind (handler k (.sec (.ask _)) _) _)) = _
  rw [e]; exact ⟨_, rfl⟩
theorem game_g (w y s) : ∃ u : Stream, game k g (.fn (.g w y)) s = .pure (u, s) ∧ ∀ sid ω (i : Fin 21), w = label "tie" →
    y = encode [List.ofFn sid, pack [(false, 12)] (ofP (nth ω)), le 2 i] → ∀ n : Fin 1280, nth u n = oraTab k g (.tie sid ω) i n := by
  obtain ⟨z, v, e⟩ := hand_ask k (.g w y) (s.1.2, s.2)
  rw [game, host_serve]
  show ∃ u : Stream, fixed g (raise (_ <$> Prog.bind (handler k (.sec (.ask _)) _) _)) = _ ∧ _
  rw [e]
  show ∃ u : Stream, fixed g (raise (_ <$> Prog.serve (handler k) (_ <$> dite _ _ _) _)) = _ ∧ _
  split <;> rename_i h
  · show ∃ u : Stream, fixed g (raise (_ <$> Prog.bind (handler k (.ora _) _) _)) = _ ∧ _
    rw [hand_ora]
    exact ⟨_, rfl, fun sid ω i _ b n => (dif_pos (by omega)).trans ((if_pos n.2).trans ((dif_pos n.2).trans (congrArg
      (fun x : Dig × Omega × Fin 21 => oraTab k g (.tie x.1 x.2.1) x.2.2 n) (Byte.tie_apart (sid, ω, i) _ (b.symm.trans h.2.choose_spec)).symm)))⟩
  · exact ⟨_, rfl, fun sid ω i a b => absurd ⟨a, (sid, ω, i), b⟩ h⟩
theorem law_each {h : (x : Q) → σ → PMF (R x × σ)} {s} : ∀ {n} {f : Fin n → Prog Q R α} {v : Fin n → α}, (∀ i, lawWith h (f i) s = .pure (v i, s)) →
    lawWith h (each n f) s = .pure (v, s)
  | 0, _, v, _ => by rw [Subsingleton.elim v Fin.elim0]; rfl
  | n + 1, f, v, e => by
    rw [each, lawWith_seq, e 0, PMF.pure_bind, lawWith_seq, law_each fun i => e i.succ, PMF.pure_bind]
    exact congrArg (fun u => PMF.pure (u, s)) (Fin.cons_self_tail v)
variable {k g}
/-- The calls that stand for a move get the answer of the game. -/
theorem written_same (c : Chunks) (w : Whole) (fit : G.Fit) {pk s} (r : Reached k g pk s) (x : ByteMove G) :
    lawWith (fun z s => lawWith (game k g) (Call.read z) s) (written x) s = game k g x s := by
  have part {f : Fun} {β} {u : f.Ans} (e : game k g (.fn f) s = .pure (u, s)) (t : f.Ans → β) :
      lawWith (game k g) (t <$> call (ByteMove.fn f)) s = .pure (t u, s) := by rw [lawWith_map, lawWith_call, e, PMF.pure_map]
  have stream {H} {f : _ → Prog (Call G) Call.Reply Chunk} {u : Stream} (e : ∀ i : Fin (2 ^ 14), lawWith H (f i) s = .pure (chunk i u, s)) :
      lawWith H (joined <$> each _ f) s = .pure (u, s) := by rw [lawWith_map, law_each e, PMF.pure_map, c]
  rcases x with (y | y | ⟨sid, ω⟩) | (y | ⟨a, y⟩ | ⟨key, a, y⟩) | _ | _ | _ | _ | _ | _ | _ | _ | h
  case ora.tie =>
    rw [game_ora]
    refine law_each fun i => ?_
    obtain ⟨u, e, t⟩ := game_g k g _ _ s
    rw [lawWith_map, lawWith_call, Call.read, part e, PMF.pure_map]
    exact congrArg (fun v => PMF.pure (v, s)) (funext fun n => (congrArg (nth u) (zero_add _)).trans (t sid ω i rfl rfl n))
  case fn.g => exact (game_g k g a y s).elim fun u e => (stream fun i => (lawWith_call ..).trans (part e.1 _)).trans e.1.symm
  case fn.prf => exact (game_prf k g key a y s).elim fun u e => (stream fun i => (lawWith_call ..).trans (part e _)).trans e.symm
  case fall =>
    rw [written, lawWith_map, lawWith_call, Call.read, lawWith_map, lawWith_call, PMF.map_comp]
    refine (bind_congr_support _ fun y hy => congrArg PMF.pure ?_).trans (PMF.bind_pure _)
    obtain ⟨_ | y, s'⟩ := y <;> simp only [comp_apply, decode_faithful, Option.map_none, Option.map_some]
    rw [w G k g pk s h y s' fit r hy]
  all_goals exact (lawWith_call ..).trans (lawWith_call ..)
/-- Two adversaries with one run at each table have one chance. -/
theorem chance_congr {I : Type} (Γ : Game I R α) [∀ z, Countable (Γ.V z)] {A A' : I → Prog Q R α} (h : ∀ g, ∀ y ∈ (fixed g (raise (Γ.first ()))).support,
    lawWith (fun x s => fixed g (raise (Γ.host x s))) (A y.1) y.2 = lawWith (fun x s => fixed g (raise (Γ.host x s))) (A' y.1) y.2) :
    Γ.chance A = Γ.chance A' := by
  have same (g) : fixed g (Γ.play A) = fixed g (Γ.play A') := by
    unfold Game.play play
    rw [fixed_bind, fixed_bind]
    exact bind_congr_support _ fun y hy => by rw [fixed_bind, fixed_bind, fixed_serve, fixed_serve, h g y hy]
  let : ∀ z, MeasurableSpace (Γ.V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (Γ.V z) := fun _ => ⟨fun _ => trivial⟩
  simp only [chance_eq, Threshold.Witness.lazy_eq_lintegral, same]
theorem twin_chance (c : Chunks) (w : Whole) (fit : G.Fit) (A : ByteAdversary G α) (last) :
    (onBytes k last).chance (onWire (twin A)) = (onBytes k last).chance A := by
  have : ∀ z, Countable ((onBytes k last).V z) := by
    rintro ((e | e | (_ | _ | _)) | ((_ | _ | _) | _) | _)
    exacts [e.elim, e.elim, inferInstanceAs (Countable Out), inferInstanceAs (Countable Mat), inferInstanceAs (Countable Weights), inferInstanceAs (Countable Dig),
      inferInstanceAs (Countable Stream), inferInstanceAs (Countable Stream), inferInstanceAs (Countable Stream), inferInstanceAs (Countable Stream)]
  refine chance_congr _ fun g y hy => ?_
  rw [same_host, onWire, twin, lawWith_via, lawWith_via]
  exact (lawWith_congr (Inv := Reached k g y.1) (fun x s r => (written_same c w fit r x).symm)
    (fun x s ⟨s₀, l, a, p⟩ r hr => ⟨s₀, _, a, p.snoc hr⟩) _ ⟨_, [], hy, .nil _⟩).symm
/-- The weight of the calls that stand for a move, where a query weighs at most a and each other call at most b. -/
theorem written_calls {o : Call G → Bool} {a b : ℕ} (h : ∀ z, (o z).toNat ≤ if z.isOra then a else b) (x : ByteMove G) :
    Law.Calls o (written x) (if x.isOra then 2 ^ 14 * a else b) := by
  rcases x with (_ | _ | _) | (_ | _ | _) | _ | _ | _ | _ | _ | _ | _ | _ | _
  case ora.tie => exact Law.calls_mono (calls_each fun _ => Law.calls_map.2 (calls_call _ (h _))) (Nat.mul_le_mul_right _ (by norm_num))
  case fn.g | fn.prf => exact Law.calls_map.2 (calls_each fun _ => calls_call _ (h _))
  case ora.h | ora.a | fn.hash => exact calls_call _ ((h _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))
  all_goals exact calls_call _ (h _)
theorem spends_twin {P : α → Prop} : ∀ {p : Prog (ByteMove G) ByteMove.Reply α} {n m}, Law.Spends (fun _ => false) p n (fun a _ => P a) →
    Law.Spends (fun _ => false) (p.via written) m fun a _ => P a
  | .ret _, _, _, h => h
  | .draw .., _, _, h => fun b hb => spends_twin (h b hb)
  | .ask x _, _, _, h => Law.spends_bind.2 (Law.spends_of_calls (written_calls (a := 0) (b := 0) (by simp) x) (by simp) fun y _ _ => spends_twin (h.2 y))
theorem twin_holds (c : Chunks) (w : Whole) : Twin := fun G k α A => by
  refine ⟨fun fit => twin_chance c w fit A, fun n M ⟨q, m⟩ => ?_⟩
  have few : Sends Call.isOra (twin A) M := fun i => Law.calls_mono (calls_via (k := 1) (m i) fun x => by
    have := written_calls (o := (!Call.isOra ·)) (a := 0) (b := 1) (fun z => by cases z.isOra <;> rfl) x
    cases e : x.isOra <;> simpa [e] using this) (by omega)
  refine ⟨fun i => calls_via (q i) fun x => ?_, few, fun x le h => ⟨fun i => Law.calls_mono (few i) le, fun i => ⟨?_, spends_twin (h i).2⟩⟩⟩
  · have := written_calls (o := Call.isOra) (a := 1) (b := 0) (fun z => by cases z.isOra <;> rfl) x
    cases e : x.isOra <;> simpa [e] using this
  · refine calls_via (k := 1) (h i).1 fun z => ?_
    by_cases l : Long x.B z
    · exact Law.calls_mono (written_calls (a := 0) (b := 1) (fun z => by cases z.isOra <;> simp [Bool.toNat_le]) z) (by split_ifs <;> simp [l])
    · simpa [l] using not_not.1 l
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
