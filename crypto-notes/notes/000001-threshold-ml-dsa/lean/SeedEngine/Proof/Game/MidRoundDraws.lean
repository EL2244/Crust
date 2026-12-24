import SeedEngine.Proof.Game.MidRoundField
import SeedEngine.Proof.Game.MidRoundVal
import SeedEngine.Proof.Game.MidRoundPads
/-! The padded terms that the middle game draws, and the links that match them. -/
noncomputable section
namespace SeedEngine.Proof.Game
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
variable {m : Mid G} {Γ : Ghost G} {pend : Option (G.H × ℕ)} {i j : G.H} {n n' : ℕ} {h h' : Past G} {B : G.Record} {T : G.Track}

variable {y : G.Entry} {hit : Bool → Prop} {u' : G.Msg} {w : G.Replies} {z : ℕ → G.K.Λ} {pt : ℕ → G.K.Λ × G.K.Λ} {Tp : Tape G}

namespace Pads

theorem hist_back {k : ℕ} {g : Past G} (e : (newGhost m Γ i n h B T y u' w pt).hist j k = some g) :
    (j = i ∧ k = n ∧ g = h.after (.round (newMsg m i h B T y u' w pt))) ∨ (¬ (j = i ∧ k = n) ∧ Γ.hist j k = some g) := by
  rw [new_hist] at e
  split_ifs at e with a
  · exact .inl ⟨a.1, a.2, (Option.some.inj e).symm⟩
  · exact .inr ⟨a, e⟩

theorem label_next : h.label (h.v.len + 1) = h.v.now := by simp only [Past.label, Nat.add_sub_cancel, upto_len]

/-- All other honest senders of the sum place have entered. -/
def Full (i : G.H) (h : Past G) (B : G.Record) (p : G.Place) : Prop :=
  ∀ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, (B.terms p l).isSome

/-- The sum place takes the functionality's own draw. -/
def Own (i : G.H) (h : Past G) (B : G.Record) (p : G.Place) : Prop := h.P.IsSum (.prog p) ∧ ¬ Full i h B p

/-- What the functionality adds to the offset at the last entry. -/
def extra (m : Mid G) (i : G.H) (h : Past G) (B : G.Record) (y : G.Entry) : G.Msg
  | .prog p => if h.P.IsSum (.prog p) then
      h.P.privately i (h.P.own i (m.2.1.world h.rid B).toHand h.L.priv) (h.P.replies h.v.seen) y p +
      h.P.summed (m.2.1.world h.rid B).toHand (B.run (m.2.1.F.streams B.req.prog h.rid) h.L.priv) p +
      ∑ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, ((B.terms p l).map fun a => a.1 - a.2).getD 0 else 0
  | _ => 0

/-- A message with the entries at some places taken from `w`. -/
def swapIn (A : G.Place → Prop) (u : G.Msg) (w : G.Replies) : G.Msg
  | .prog p => if A p then w p else u (.prog p)
  | x => u x

def swapPair (A : G.Place → Prop) (a : G.Msg × G.Replies) : G.Msg × G.Replies :=
  (swapIn A a.1 a.2, fun p => if A p then a.1 (.prog p) else a.2 p)

theorem swapPair_inv (A : G.Place → Prop) : Involutive (swapPair (G := G) A) := fun a => by
  refine Prod.ext (funext fun x => ?_) (funext fun p => ?_)
  · cases x <;> simp only [swapPair, swapIn]
    split_ifs <;> rfl
  · simp only [swapPair, swapIn]
    split_ifs <;> rfl

theorem swap_law (A : G.Place → Prop) (k : G.Msg) (g : G.Msg → ℝ≥0∞) :
    mean (unif G.Msg) (fun u => mean (unif G.Replies) fun w => g (swapIn A (k + u) w)) = mean (unif G.Msg) g := by
  refine (mean_unif_equiv (Equiv.addLeft k) fun u => mean (unif G.Replies) fun w => g (swapIn A u w)).trans ?_
  rw [← mean_unif_prod fun a : G.Msg × G.Replies => g (swapIn A a.1 a.2)]
  refine (mean_unif_equiv (swapPair_inv A).toPerm fun a : G.Msg × G.Replies => g a.1).trans ?_
  rw [mean_unif_prod fun a : G.Msg × G.Replies => g a.1]
  simp only [mean_const]

/-- The padded terms of the round, for the draws. -/
def drawn (m : Mid G) (i : G.H) (h : Past G) (B : G.Record) (T : G.Track) (y : G.Entry) (u' : G.Msg) (w : G.Replies) : G.Msg :=
  spreadOut m i h (closing m i h B T y) (swapIn (Own i h B) (extra m i h B y + u') w)

theorem logged_none (c : At X M m Γ i n h B T y) {x : G.Spot} (ns : ¬ h.P.IsSum x) (l : G.H) :
    logged B l x = 0 ∧ ∀ μ, uncut h.P B μ l x = μ x := by
  cases x with
  | prog p =>
    have : B.terms p l = none := by
      by_contra k
      have q := (c.name.quiet p l (Option.isSome_iff_ne_none.2 k)).2.2.2
      rw [c.req] at q
      exact ns q
    simp [logged, uncut, this, ns]
  | _ => exact ⟨rfl, fun _ => rfl⟩

theorem priv_none {P : G.Program} {x : G.Spot} (ns : ¬ P.IsSum x) (o e y) : priv P j o e y x = 0 := by
  cases x with
  | prog p =>
    simp only [priv, Program.privately]
    split
    · exact absurd ⟨p, _, _, _, _, _, rfl, ‹_›⟩ ns
    · rfl
  | _ => rfl

theorem ends_iff {x : G.Spot} (hx : Served i h x) (nb : ¬ x.IsBundle) : Ends m i h x ↔ rEnds m i h x := by
  rw [Ends, if_neg nb, rEnds, Pack.ends_sender hx.2, and_iff_right hx.2]

theorem shown_eq (c : At X M m Γ i n h B T y) {p : G.Place} (hs : h.P.IsSum (.prog p)) (hx : Served i h (.prog p)) :
    rShown m i h B T y u' w p = drawn m i h B T y u' w (.prog p) := by
  rw [drawn, spreadOut, if_pos hx, rShown]
  by_cases e : Ends m i h (.prog p)
  · obtain ⟨f, k⟩ := rOffset_ends (u' := u') c hs ((ends_iff hx (Pack.prog_not_bundle p)).1 e)
    rw [if_pos f, if_pos e, add_assoc (Program.privately ..), k, closing, if_neg (Pack.prog_not_bundle p)]
    have : ∑ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, ((B.terms p l).map fun a => a.1 - a.2).getD 0 =
        ∑ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, logged B l (.prog p) -
        ∑ l ∈ (h.P.senders (.prog p) \ G.corrupt).erase i, uncut h.P B (msg m.1 (h.v.len + 1) h.v.now l) l (.prog p) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun l _ => ?_
      simp only [logged, uncut, if_pos hs]
      cases B.terms p l <;> simp
    rw [this]
    simp only [priv, rKappa]
    unfold rLas
    abel
  · have e' : ¬ rEnds m i h (.prog p) := fun k => e ((ends_iff hx (Pack.prog_not_bundle p)).2 k)
    rw [if_neg e, swapIn]
    by_cases f : Full i h B p
    · have o : ¬ Own i h B p := fun o => o.2 f
      unfold Full at f
      rw [if_pos f, if_neg o, rOffset, if_neg e', Pi.add_apply, extra, if_pos hs]
      abel
    · have o : Own i h B p := ⟨hs, f⟩
      unfold Full at f
      rw [if_neg f, if_pos o]

theorem plain_eq (c : At X M m Γ i n h B T y) {x : G.Spot} (ns : ¬ h.P.IsSum x) (hx : Served i h x) :
    newMsg m i h B T y u' w pt x = drawn m i h B T y u' w x := by
  rw [drawn, spreadOut, if_pos hx]
  by_cases nb : x.IsBundle
  · obtain ⟨b, rfl⟩ := nb
    rw [newMsg_bundle c hx.1]
    have k : Ends m i h (.bundle b) ↔ ¬ #(h.P.earlier (m.1.sent (h.v.len + 1) h.v.now)) + Fintype.card G.σ <
        #(h.P.preparers \ G.corrupt) := by rw [Ends, if_pos ⟨b, rfl⟩, and_iff_right hx.1, and_iff_right hx.2, not_lt]
    by_cases e : Ends m i h (.bundle b)
    · rw [if_pos e, closing, if_pos ⟨b, rfl⟩]
      simp only [Program.packed, if_neg (k.1 e)]
      rfl
    · rw [if_neg e]
      simp only [Program.packed, if_pos (not_not.1 (mt k.2 e)), swapIn, Pi.add_apply, extra, zero_add]
  by_cases e : Ends m i h x
  · rw [if_pos e, newMsg_ends c ((ends_iff hx nb).1 e) hx.2 ns nb, closing, if_neg nb, priv_none ns, sum_eq_zero fun l _ => (logged_none c ns l).1]
    simp only [(logged_none c ns _).2, add_zero]
    rfl
  · rw [if_neg e, newMsg_open c hx.1 hx.2 (fun k => e ((ends_iff hx nb).2 k)) ns nb]
    cases x with
    | prog p =>
      have o : ¬ Own i h B p := fun o => ns o.1
      simp only [swapIn, if_neg o, Pi.add_apply, extra, if_neg ns, zero_add]
    | _ => simp only [swapIn, Pi.add_apply, extra, zero_add]

theorem uncut_new (c : At X M m Γ i n h B T y) {x : G.Spot} (hx : Served i h x) :
    uncut h.P (rEnter m i h B T y u' w).2 (newMsg m i h B T y u' w pt) i x = drawn m i h B T y u' w x := by
  by_cases s : h.P.IsSum x
  · obtain ⟨p, _, _, _, _, _, rfl, -⟩ := id s
    have r : h.P.round p = h.v.len + 1 := (when_prog (by rw [hx.1]; omega)).symm.trans hx.1
    rw [uncut, if_pos s, (rEnter_terms (pt := pt) c s r hx.2).1, ← shown_eq c s hx]
    rfl
  · rw [← plain_eq (pt := pt) c s hx]
    cases x <;> simp only [uncut, if_neg s]

theorem uncut_old (c : At X M m Γ i n h B T y) (μ : G.Msg) {x : G.Spot} (ne : ¬ (j = i ∧ h.P.when x = h.v.len + 1))
    (h0 : h.P.when x ≠ 0) : uncut h.P (rEnter m i h B T y u' w).2 μ j x = uncut h.P B μ j x := by
  cases x with
  | prog p => simp only [uncut]; rw [rEnter_terms_ne c p j fun k => ne ⟨k.1, (when_prog h0).trans k.2.2.1⟩]
  | _ => rfl

theorem new_tbl (u : G.Table) : tbl (newMid m i n h B T hit y u' w z pt Tp) u = tbl m u :=
  tbl_congr (m' := newMid m i n h B T hit y u' w z pt Tp) (m := m) rFunc_hid rfl rfl u

/-- The links that match after the round are those that matched before and give the drawn terms. -/
theorem matches_new (c : At X M m Γ i n h B T y) (u : G.Table) :
    Matches X (newMid m i n h B T hit y u' w z pt Tp) (newGhost m Γ i n h B T y u' w pt) u ↔
      Matches X m Γ u ∧ h.L.padded (tbl m u h.P) i y = drawn m i h B T y u' w := by
  have sent := c.sent
  have lt := c.lt
  have hon : h.on (h.v.len + 1) = h.L := by simp only [Past.on, Nat.add_sub_cancel, upto_len]
  have macs : ∀ rid (q : (G.H → Option (G.H → G.Mac)) → Prop),
      (∀ T', (newMid m i n h B T hit y u' w z pt Tp).1.tracks rid = some T' → q T'.macs) ↔
        ∀ T', m.1.tracks rid = some T' → q T'.macs := fun rid q => by
    rw [new_tracks]
    split_ifs with e
    · subst e; rw [c.hT]; simp only [Option.some.injEq, forall_eq']; rfl
    · rfl
  have old : ∀ j k g, Γ.hist j k = some g → ∀ x, g.P.when x ≠ 0 → g.P.when x ≤ g.sent → ∀ q : Spot.V G x → Prop,
      (∀ B', (newMid m i n h B T hit y u' w z pt Tp).2.1.F.records g.rid = some B' →
        q (uncut g.P B' (msg (newMid m i n h B T hit y u' w z pt Tp).1 (g.P.when x) (g.label (g.P.when x)) j) j x)) ↔
      ∀ B', m.2.1.F.records g.rid = some B' → q (uncut g.P B' (msg m.1 (g.P.when x) (g.label (g.P.when x)) j) j x) :=
    fun j k g hg x h0 hle q => by
      rw [new_msg, if_neg fun a => (sender c.hX c.hs c.hh hg (by omega) hle a.2.1).1 a.2.2, new_F, rFunc_records c.hB]
      split_ifs with e
      · obtain ⟨B', T', a, -, ro⟩ := c.hs.run _ _ _ hg
        rw [e, c.hB] at a
        obtain rfl := Option.some.inj a
        have eP : g.P = h.P := congrArg (·.prog) (ro.record.2.1.symm.trans c.req)
        rw [e, c.hB]
        simp only [Option.some.injEq, forall_eq']
        rw [eP] at h0 hle ⊢
        rw [uncut_old c _ (fun a => ?_) h0]
        obtain ⟨rfl, a⟩ := a
        obtain ⟨-, rfl⟩ := c.hs.same_run c.hX hg c.hh e
        omega
      · rfl
  constructor
  · intro k
    refine ⟨fun j l g hg => ?_, funext fun x => ?_⟩
    · by_cases e : j = i ∧ l = n
      · obtain ⟨rfl, rfl⟩ := e
        obtain rfl : g = h := Option.some.inj (hg.symm.trans c.hh)
        obtain ⟨k1, k2, -⟩ := k j l _ (by rw [new_hist, if_pos ⟨rfl, rfl⟩])
        rw [new_tbl] at k1 k2
        refine ⟨fun T' a e => (macs g.rid fun μ => μ j = some a → _).1 (fun T' e => k1 T' a e) T' e,
          fun hp B' hB' x e h0 hle hj he => ?_, fun _ a => by omega⟩
        exact (old j l g hg x h0 hle fun a => a = _).1 (fun B'' hB'' => k2 hp B'' hB'' x e h0 (Nat.le_succ_of_le hle) hj he) B' hB'
      · obtain ⟨k1, k2, k3⟩ := k j l g (by rw [new_hist, if_neg e, hg])
        rw [new_tbl] at k1 k2 k3
        exact ⟨fun T' a e => (macs g.rid fun μ => μ j = some a → _).1 (fun T' e => k1 T' a e) T' e,
          fun hp B' hB' x e h0 hle hj he =>
            (old j l g hg x h0 hle fun a => a = _).1 (fun B'' hB'' => k2 hp B'' hB'' x e h0 hle hj he) B' hB', k3⟩
    · by_cases s : Served i h x
      · obtain ⟨-, k2, -⟩ := k i n _ (by rw [new_hist, if_pos ⟨rfl, rfl⟩])
        have := k2 c.hp _ (by rw [new_F, rFunc_records c.hB]; exact if_pos rfl) x y (by show h.P.when x ≠ 0; rw [s.1]; omega)
          (by show h.P.when x ≤ h.sent + 1; rw [s.1]; omega) s.2 (by show h.entry (h.P.when x) = _; rw [s.1, ← sent]; exact c.hy)
        change uncut h.P _ (msg _ (h.P.when x) (h.label (h.P.when x)) i) i x = (h.on (h.P.when x)).padded _ i y x at this
        rw [s.1, label_next, new_msg, if_pos ⟨rfl, rfl, rfl⟩, new_tbl, hon, uncut_new c s] at this
        exact this.symm
      · have a' : ¬ (h.L.req.prog.when x = h.L.view.len + 1 ∧ i ∈ h.L.req.prog.senders x) := s
        simp only [drawn, spreadOut, if_neg s, Live.padded, if_neg a']
  · rintro ⟨k, d⟩ j l g hg
    rw [new_tbl]
    rcases hist_back hg with ⟨rfl, rfl, rfl⟩ | ⟨ne, hg⟩
    · obtain ⟨k1, k2, -⟩ := k j l h c.hh
      refine ⟨fun T' a e => (macs h.rid fun μ => μ j = some a → _).2 (fun T' e => k1 T' a e) T' e,
        fun hp B' hB' x e h0 hle hj he => ?_, fun _ a => ?_⟩
      · change uncut h.P _ (msg _ (h.P.when x) (h.label (h.P.when x)) j) j x = (h.on (h.P.when x)).padded (tbl m u h.P) j e x
        change h.P.when x ≤ h.sent + 1 at hle
        by_cases r : h.P.when x = h.v.len + 1
        · change h.entry (h.P.when x) = _ at he
          rw [r, ← sent, c.hy] at he
          obtain rfl := Option.some.inj he
          change _ = some B' at hB'
          rw [show (h.after (.round (newMsg m j h B T y u' w pt))).rid = h.rid from rfl, new_F, rFunc_records c.hB, if_pos rfl] at hB'
          obtain rfl := Option.some.inj hB'
          rw [r, label_next, new_msg, if_pos ⟨rfl, rfl, rfl⟩, hon, uncut_new c ⟨r, hj⟩, d]
        · exact (old j l h c.hh x h0 (by omega) fun a => a = _).2
            (fun B'' hB'' => k2 hp B'' hB'' x e h0 (by omega) hj he) B' hB'
      · change h.sent + 1 = h.P.last + 1 at a; omega
    · obtain ⟨k1, k2, k3⟩ := k j l g hg
      exact ⟨fun T' a e => (macs g.rid fun μ => μ j = some a → _).2 (fun T' e => k1 T' a e) T' e,
        fun hp B' hB' x e h0 hle hj he =>
          (old j l g hg x h0 hle fun a => a = _).2 (fun B'' hB'' => k2 hp B'' hB'' x e h0 hle hj he) B' hB', k3⟩

end Pads

end SeedEngine.Proof.Game
