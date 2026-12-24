import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeQueryWalk
import Refine.GyreHelpedBatch.Proof.Play.Hashed.CodeFrame
import Refine.GyreHelpedBatch.Proof.Play.Hashed.NumbersStep
/-! # Calls of the function: frames and the model's oracles -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Polynomial hiding X
variable {c : Scene} {D : Lot c} {ω : Table c.p lock} {k k' : Notes c} {B B' B'' : Back c} {t t' : Trace c} {τ : Bool} {w : Where c}
/-- Only coins of batches and values of `G` enter the table. -/
structure QSame (B B' : Back c) : Prop where
  rest : B'.s = B.s ∧ B'.C = B.C
  le : B.T.Le B'.T
  streams : ∀ lab g a j, B'.T (.stream lab g a j) = B.T (.stream lab g a j)
  pads : (∀ y, B'.T (.pad1 y) = B.T (.pad1 y)) ∧ (∀ y, B'.T (.pad2 y) = B.T (.pad2 y)) ∧ ∀ y, B'.T (.pad3 y) = B.T (.pad3 y)
theorem QSame.refl (B : Back c) : QSame B B := ⟨⟨rfl, rfl⟩, .refl _, fun _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
theorem QSame.trans (h : QSame B B') (h' : QSame B' B'') : QSame B B'' :=
  ⟨⟨h'.rest.1.trans h.rest.1, h'.rest.2.trans h.rest.2⟩, h.le.trans h'.le, fun _ _ _ _ => (h'.streams ..).trans (h.streams ..),
    fun _ => (h'.pads.1 _).trans (h.pads.1 _), fun _ => (h'.pads.2.1 _).trans (h.pads.2.1 _), fun _ => (h'.pads.2.2 _).trans (h.pads.2.2 _)⟩
/-- Only the lists of strings, digests and streams change. -/
def QNoted (k k' : Notes c) : Prop := ∃ a b d, k' = { k with strange := a, seen := b, asked := d }
theorem query_mirror {q v} (m : Mirror D ω k t B) (h : Go D.u τ (step ω D.zero q (k, B)) t (v, k', B') t') (nb : ¬ t'.bad)
    (s : QSame B B') (n : QNoted k k') : Mirror D ω k' t' B' ∧ Stable k k' := by
  have cm := num_step m h nb
  obtain ⟨n1, n2, n3, n4, n5, st⟩ := And.intro cm.numbered (And.intro cm.solid (And.intro cm.noted (And.intro cm.counts (And.intro cm.seen cm.stable))))
  have gr : Grows t t' := steady_grows.step _ _ _ _ _ _ _ h
  obtain ⟨a, b, d, rfl⟩ := n
  obtain ⟨s', T', C'⟩ := B'
  obtain ⟨rfl, rfl⟩ : s' = B.s ∧ C' = B.C := s.rest
  refine ⟨⟨n1, n2, n3, n4, n5, fun ρ tk u x y e => let ⟨r, hr⟩ := m.cells ρ tk u x y e; ⟨r, hr.mono st⟩, fun C le => ?_⟩, st⟩
  have g := m.good C le
  exact ⟨g.reach, g.procs.frame g.reach (.refl _) List.prefix_rfl rfl (fun _ _ _ => .rfl) rfl rfl st s.le (.refl _),
    g.labels.frame (fun _ _ => .rfl) rfl rfl st s.le s.streams gr,
    g.signers.frame g.reach (.refl _) st rfl rfl rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩⟩
theorem query_coded {st} (m : Mirror D ω k t B) (h : Coded D ω k st B) (sb : Stable k k') (s : QSame B B') (n : QNoted k k')
    (coins : CoinsOk D k' B'.T) (lock : ∀ y v, B'.T (.g y) = some v → ∃ n S, NameOf D k' y.1.1 n S ∧
      let z := lockInp (thirdLink D n y.1) y.2.1 y.2.2; v = fun p : Fin 640 => D.O.values z.1 z.2 p) : Coded D ω k' st B' := by
  obtain ⟨a, b, d, rfl⟩ := n
  obtain ⟨s', T', C'⟩ := B'
  obtain ⟨rfl, rfl⟩ : s' = B.s ∧ C' = B.C := s.rest
  refine ⟨h.live, h.keys, h.counts, coins, h.cells.frame sb, h.masks.frame sb s.streams,
    ⟨fun a msg w e => let ⟨n, S, h1, h2⟩ := h.pads.one a msg w (s.pads.1 _ ▸ e); ⟨n, S, h1.mono sb, h2⟩,
      fun a msg b w e => let ⟨n, S, h1, h2⟩ := h.pads.two a msg b w (s.pads.2.1 _ ▸ e); ⟨n, S, h1.mono sb, h2⟩,
      fun y w e => let ⟨n, S, h1, h2⟩ := h.pads.three y w (s.pads.2.2 _ ▸ e); ⟨n, S, h1.mono sb, h2⟩, lock⟩,
    h.logs.frame sb rfl rfl (fun _ => id) (fun _ => id), fun C le => (h.parties C le).frame (m.good C le) (.refl _) sb s.le none none
      (fun _ _ => ⟨rfl, rfl, fun _ => rfl⟩) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ e => nomatch e) fun _ e => nomatch e⟩

/-- A call of the model's coin hash or `G`. -/
theorem query_ask {mv : Move c.p lock} {x : Oracle c.p lock} {v} (h1 : isJoin mv = false) (h3 : third mv = false) {f : x.Reply → mv.Reply}
    (e : ∀ ω s, answer (Q := W.Q) (R := W.R) H GyreHelped.expand slots ω mv s = (fun y => (f y, s)) <$> ask x)
    (h : Go D.u τ (back ω w mv B) t (v, B') t') : B'.s = B.s ∧ B'.C = B.C ∧ ∃ y, v = f y ∧ Go D.u τ (cached w (.inr x) B.T) t (y, B'.T) t' := by
  obtain ⟨e1, g⟩ := (go_back h1 h3).1 h
  rw [e] at g
  obtain ⟨y, g, e2⟩ := serves_map.1 g
  obtain ⟨e3, e4⟩ := Prod.mk.inj e2
  exact ⟨e4.symm, e1, y, e3.symm, serves_call.1 g⟩
theorem query_off {x : Oracle c.p lock} {y T T'} (g : Go D.u τ (cached w (.inr x) T) t (y, T') t') (z) (ne : z ≠ x) : T' z = T z := by
  rcases go_cached.1 g with ⟨_, -, -, e, -⟩ | ⟨-, _, -, -, e⟩ <;> rw [e]
  exact update_of_ne ne _ _
theorem query_same {x : Oracle c.p lock} {y} (hx : (∃ z, x = .coin z) ∨ ∃ z, x = .g z) (e : B'.s = B.s ∧ B'.C = B.C)
    (g : Go D.u τ (cached w (.inr x) B.T) t (y, B'.T) t') : QSame B B' := by
  have off := query_off g
  refine ⟨e, (cached_le g).1, fun _ _ _ _ => off _ ?_, fun _ => off _ ?_, fun _ => off _ ?_, fun _ => off _ ?_⟩ <;>
    rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> nofun
/-- The first values of the function at `z`. -/
def heads (D : Lot c) (n : ℕ) (z : Inp) : Fin n → Fq := fun i => D.O.values z.1 z.2 i
theorem query_front {n z v} (h : cut z = n) (g : Go D.u true (frontAt n z) t v t') : v = heads D n z := by
  subst h
  rw [frontAt, dif_pos rfl] at g
  obtain ⟨f, g', e⟩ := go_map.1 g
  have hf : f = D.u (.front z) := (go_fresh.1 g').1 rfl
  rw [← e, hf]
  funext i
  have : i.val < 2 ^ 30 := i.2.trans_le (by unfold cut; split_ifs <;> omega)
  simp only [heads, Lot.O, oraclesOf, dif_pos this, Lot.g, lead, i.2, dif_pos]
  rfl
theorem query_lead {n z} (h : cut z = n) : lead (heads D n z) (D.u (.back z)) = D.g (.val z) := by
  subst h
  funext i
  simp only [lead, Lot.g, heads, Lot.O, oraclesOf]
  by_cases h1 : i.val < cut z
  · simp only [h1, dif_pos, i.2]
  · simp only [h1, dif_neg, not_false_eq_true]
theorem coinPoint_cut (T ρ rid V tag) : cut (coinPoint D T ρ rid V tag) = 16 := by cases tag <;> simp [cut, coinPoint, coinInput]
/-- A coin of a batch, at the point of its name. -/
theorem query_coin {ρ V tag v rid} (g : Go D.u true (cached w (.inr (.coin (.inl (ρ, V), tag))) B.T) t (v, B'.T) t')
    (hw : w.coinIn V tag = pure (coinPoint D B.T ρ rid V tag)) (hn : RidIs D k ρ rid) (one : ∀ r, RidIs D k ρ r → r = rid)
    (prior : (∀ i, tag ≠ .coin i) → (priorCoin B.T ρ V).isSome) (ok : CoinsOk D k B.T) :
    v = heads D 16 (coinPoint D B.T ρ rid V tag) ∧ B'.T (.coin (.inl (ρ, V), tag)) = some v ∧ CoinsOk D k B'.T := by
  rcases go_cached.1 g with ⟨y, e, ev, e', -⟩ | ⟨e, y, g', ev, e'⟩ <;> obtain rfl : y = v := ev.symm
  · obtain ⟨r, h1, -, h3⟩ := ok _ _ _ _ e
    rw [e']; exact ⟨one r h1 ▸ h3, e, ok⟩
  have le := (cached_le g).1
  obtain ⟨z, t₁, g1, g2⟩ := go_bind.1 (show Go D.u true (w.coinIn V tag >>= frontAt 16) t y t' from g')
  rw [hw] at g1
  obtain ⟨rfl, rfl⟩ := go_pure.1 g1
  have val := query_front (coinPoint_cut ..) g2
  have keep {ρ' rid' V' tag'} (p : (∀ i, tag' ≠ .coin i) → (priorCoin B.T ρ' V').isSome) :
      coinPoint D B'.T ρ' rid' V' tag' = coinPoint D B.T ρ' rid' V' tag' ∧ ((∀ i, tag' ≠ .coin i) → (priorCoin B'.T ρ' V').isSome) := by
    have same (n : ∀ i, tag' ≠ .coin i) : priorCoin B'.T ρ' V' = priorCoin B.T ρ' V' := by
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 (p n); exact (le _ _ hr).trans hr.symm
    refine ⟨?_, fun n => same n ▸ p n⟩
    cases tag' <;> simp only [coinPoint] <;> rw [same nofun]
  refine ⟨val, by rw [e']; exact update_self .., fun ρ' V' tag' v' h => ?_⟩
  by_cases m : (Oracle.coin (.inl (ρ', V'), tag') : Oracle c.p lock) = .coin (.inl (ρ, V), tag)
  · cases m
    rw [e', update_self] at h; cases h
    exact ⟨rid, hn, (keep (rid' := rid) prior).2, by rw [(keep prior).1]; exact val⟩
  · rw [e', update_of_ne m] at h
    obtain ⟨r, h1, h2, h3⟩ := ok _ _ _ _ h
    exact ⟨r, h1, (keep (rid' := r) h2).2, by rw [(keep h2).1]; exact h3⟩
end Refine.GyreHelpedBatch.Play.Hashed
