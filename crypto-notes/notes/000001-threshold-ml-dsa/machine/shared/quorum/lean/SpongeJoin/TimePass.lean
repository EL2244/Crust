import Adaptive.TPass
import SpongeJoin.TimeRed
import SpongeJoin.TimeDef
/-! The commands of the reduction pass the clock of the model, with adaptive corruptions. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO E2E.AK E2E.AX E2E.AC Fields MM Spec Classical
variable [Kit]
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {E : Env} {pad : Tbl} {Ω : Pt → Big} {Z : Size}
  {D : RO.Clock} {c : CSt} {l : List Party} {ps : List CProc} {α β : Type}

theorem playA_inv {q : RCmdA K} {k : RAnsA K → RCA α} {z b r} (g : Gives Ω (playA Z E (.ask q k) z b) r) :
    ∃ a z' b', Gives Ω ((rctrlA Z.cap E Z.n false z q).via (boxPA codec Z.k Z.r) b) ((a, z'), b') ∧ Gives Ω (playA Z E (k a) z' b') r := by
  unfold playA at g ⊢
  rw [Prog.via, via_bind] at g
  obtain ⟨y, a, b⟩ := Gives.bind_iff.1 g
  exact ⟨y.1.1, y.1.2, y.2, a, b⟩
theorem easy_lenA {q : RCmd K} (h : Easy q) {z z' : ZA K} {b b' a} (e : c.procs.length = z.s.procs.length)
    (g : Gives Ω ((rctrlA Z.cap E Z.n false z (.c q)).via (boxPA codec Z.k Z.r) b) ((.a a, z'), b')) :
    (obs D c q a).procs.length = z'.s.procs.length := by
  rcases ctrl_cases Z.cap E Z.n false z q with k | ⟨y, rfl, k⟩ | ⟨U, m, k⟩ <;> rw [k] at g
  · cases g; cases q <;> first | exact h.elim | exact e
  · exact Ty.all_gives (T := advA z y) (p := fun r => c.procs.length = r.2.s.procs.length)
      (fun a => by cases a <;> first | exact SK.All.fail _ | exact e) g
  · have k : rctrl U Z.cap E Z.n false z.s q = rctrl U Z.lim.cap E Z.lim.n false z.s q := by cases q <;> first | exact h.elim | rfl
    rw [goA, Prog.map, via_bind, up_via, k] at g
    obtain ⟨⟨r, b₁⟩, g1, g2⟩ := Gives.bind_iff.1 g
    cases g2
    exact rets_via (easy_len h e) g1
attribute [local irreducible] rctrlA in
theorem passA {p : α → CSt → Prop} {T : RC α} : ∀ {c z b x z' b'}, Thru D p T c → Asks (Clear l ps) T → ps <+: c.procs →
    Gives Ω (playA Z E (upA T) z b) ((x, z'), b') → ∃ c', Gives Ω (playA Z E ((belowA (upA T)).via (clkA D) (c, l)) z b) (((x, c', l), z'), b') ∧
      p x c' ∧ (Rooted c → Rooted c') ∧ (Asks Easy T → c.procs.length = z.s.procs.length → c'.procs.length = z'.s.procs.length) := by
  induction T with
  | ret y => intro c z b x z' b' h _ _ g; cases g; exact ⟨c, rfl, h, id, fun _ e => e⟩
  | coin d k ih => exact fun _ _ _ g => g.elim
  | ask q k ih =>
    intro c z b x z' b' h s f g
    rw [upA] at g ⊢
    obtain ⟨a, z₁, b₁, g1, g2⟩ := playA_inv g
    cases a with
    | opened y => exact g2.elim
    | a y =>
      obtain ⟨c', k1, k2, k3, k4⟩ := ih y (h.2 y) (s.2 y) (f.trans (obs_keeps q y).1) g2
      refine ⟨c', ?_, k2, fun r => k3 ((obs_keeps q y).2 r), fun v e => k4 (v.2 y) (easy_lenA v.1 e g1)⟩
      have n : ¬ Struck (K := K) (c, l) (.base q) := fun ⟨j, X, t, x1, x2⟩ => by
        obtain ⟨V, v1, v2⟩ := s.1 j t
        obtain ⟨m, e⟩ := f
        have x1 : c.procs[j]? = some X := x1
        rw [← e, List.getElem?_append_left (List.getElem?_eq_some_iff.1 v1).1, v1] at x1
        cases x1; exact v2 x2
      rw [belowA, Prog.via, clkA, if_neg n, clk_base h.1, upC, Prog.map, Prog.bind, Prog.bind]
      exact playA_ask g1 k1

theorem red_clear {W : Num → Com} {U : Setup} {s : Shadow} {T : Time} (h : Sync W s T c) (q : Cmd XQ) (hq : ∀ p ∈ s.w.actor q, party p ∉ l) :
    Asks (Clear l c.procs) (red code room W U E pad s q) := by
  have tail := fun {γ : Type} (T : Orc γ) => asks_imp (clear_aside (l := l) (ps := c.procs)) (onto_aside E pad T)
  have own : ∀ {n P j}, s.w.procs[n]? = some P → party P.who ∉ l → j ∈ (s.ix.getD n none).toList → ∃ X, c.procs[j.1]? = some X ∧ X.p ∉ l :=
    fun {n P j} a b m => by
      obtain ⟨Q, _, X, a1, -, a3, a4, -⟩ := h.procs n j (Option.mem_toList.1 m)
      cases a.symm.trans a1
      exact ⟨X, a3, a4 ▸ b⟩
  cases q with
  | xof p => exact LazyTools.asks_map (askR_only (fun _ => clear_aside _ trivial) (fun _ => clear_aside _ trivial) ..) _
  | make p =>
    simp only [red]; split
    · exact ⟨clear_aside _ trivial, fun a => by cases a <;> first | exact LazyTools.asks_map (tail _) _ | exact fun b => b.elim⟩
    · trivial
  | claim p ek =>
    simp only [red]; split
    · refine LazyTools.asks_map (give_asks fun q m => ?_) _
      split at m
      · rw [List.mem_singleton.1 m]; exact clear_aside _ trivial
      · cases m
    · trivial
  | start p e other a b inp coins => exact asks_imp clear_easy (start_easy ..)
  | call n e inp msg =>
    simp only [red]; split
    · next P hP =>
      split
      · refine LazyTools.asks_bind (give_asks fun q m j t => ?_) fun _ => LazyTools.asks_map (tail _) _
        obtain ⟨i, i1, i2⟩ := List.mem_flatMap.1 m
        obtain ⟨t1, -, t3⟩ := cmds_toward _ _ _ _ _ _ _ q i2
        have e := t.resolve_right (t3 j)
        cases (t1.resolve_left (by rw [e]; nofun)).symm.trans e
        exact own hP (hq _ (by simp only [World.actor, hP]; rfl)) i1
      · trivial
    · trivial
  | copy n kg =>
    simp only [red]; split
    · next P hP =>
      split
      · refine LazyTools.asks_map (give_asks fun q m j t => ?_) _
        obtain ⟨i, i1, rfl⟩ := List.mem_map.1 m
        cases t.resolve_left nofun
        exact own hP (hq _ (by simp only [World.actor, hP]; rfl)) i1
      · trivial
    · trivial
  | hear p inp =>
    simp only [red]; split
    · refine LazyTools.asks_bind (give_asks fun q m => ?_) fun _ => LazyTools.asks_map (tail _) _
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
      exact clear_aside _ trivial
    · trivial
attribute [local irreducible] rctrlA in
theorem passF {x : Shade} {p : Id} (f : Corruptible x.W p) {z b r z' b'} (g : Gives Ω (playA Z E (redF code E pad x p) z b) ((r, z'), b')) :
    ∃ l', (∀ q ∈ l', q ∈ party p :: l) ∧ Gives Ω (playA Z E ((belowA (redF code E pad x p)).via (clkA D) (c, l)) z b) (((r, c, l'), z'), b') := by
  rw [redF, if_pos f] at g ⊢
  obtain ⟨a, z₁, b₁, g1, g2⟩ := playA_inv g
  rw [belowA, Prog.via, clkA, Prog.bind]
  match a, g1, g2 with
  | .a _, _, g2 => exact g2.elim
  | .opened none, g1, g2 => cases g2; exact ⟨_, fun _ m => m, playA_ask g1 rfl⟩
  | .opened (some y), g1, g2 =>
    dsimp only at g2
    rw [playA_bind] at g2
    obtain ⟨⟨⟨v, z₂⟩, b₂⟩, g3, g4⟩ := Gives.bind_iff.1 g2
    obtain ⟨_, k, rfl, -⟩ := passA (D := D) (c := c) (l := party p :: l) (p := fun _ c' => c = c')
      (thru_aside (onto_aside ..) fun _ => rfl) (asks_imp clear_aside (onto_aside ..)) (List.prefix_refl _) g3
    have go : ∀ {S : World Lang.Store → RCA ((Threshold.Ans ⊕ Loot Lang.Store) × Shade)} {l'},
        Gives Ω (playA Z E ((belowA (S v)).via (clkA D) (c, party p :: l)) z₂ b₂) (((r, c, l'), z'), b') →
        Gives Ω (playA Z E ((belowA ((upA (onto (askR E pad) (redoAll (codeMachine code) p (secretOf y.2.1 y.2.2) (actsOf x.acts p)))).bind S)).via
          (clkA D) (c, party p :: l)) z₁ b₁) (((r, c, l'), z'), b') := fun e => by
      rw [belowA_bind, via_bind, playA_bind]; exact k.bind e
    dsimp only at g4
    split at g4
    · next n =>
      obtain ⟨a', z₃, b₃, g5, g6⟩ := playA_inv g4
      cases g6
      refine ⟨match a' with | .opened _ => party p :: party p :: l | _ => party p :: l, fun q m => ?_, playA_ask g1 (go ?_)⟩
      · cases a' with
        | a _ => exact m
        | opened _ => exact (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) id
      · rw [if_pos n, belowA, Prog.via, clkA, Prog.bind]
        refine playA_ask g5 ?_
        cases a' <;> rfl
    · next n =>
      cases g4
      exact ⟨_, fun _ m => m, playA_ask g1 (go (by rw [if_neg n]; rfl))⟩
end Threshold.Moulin.Ora
