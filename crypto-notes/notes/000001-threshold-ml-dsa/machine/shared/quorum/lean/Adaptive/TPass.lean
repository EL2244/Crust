import Adaptive.TDef
import Adaptive.JCorruption
import Moulin.TRed
import Model.AX.Lost
/-! The commands of the reduction pass the clock of the model, with adaptive corruptions. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO E2E.AK E2E.AX E2E.AC Fields MM Spec Classical
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop} {E : Env} {pad : Orc.Pad} {Ω : Pt → Big} {Z : Size}
  {D : RO.Clock} {c : CSt} {l : List Party} {ps : List CProc} {α β : Type}

theorem belowA_bind (T : RCA α) (f : α → RCA β) : belowA (T.bind f) = (belowA T).bind fun a => belowA (f a) := by
  induction T with
  | ret a => rfl
  | ask q k ih => exact congrArg _ (funext ih)
  | coin d k ih => exact congrArg _ (funext ih)
/-- The command names no process of a party in l. -/
def Clear (l : List Party) (ps : List CProc) (q : RCmd K) : Prop := ∀ h, q.target = some h ∨ q = .copy h → ∃ X, ps[h]? = some X ∧ X.p ∉ l
/-- Each process and act is of a party that has drawn. -/
def Rooted (c : CSt) : Prop := (∀ X ∈ c.procs, ∃ d ∈ c.draws, d.1 = X.p) ∧ ∀ a ∈ c.acts, ∃ d ∈ c.draws, d.1 = a.1
theorem obs_keeps (q : RCmd K) (a : RAns K) : c.procs <+: (obs D c q a).procs ∧ (Rooted c → Rooted (obs D c q a)) := by
  have z : c.procs <+: c.procs ∧ (Rooted c → Rooted c) := ⟨List.prefix_refl _, id⟩
  have tg : ∀ h, let c' := (match c.procs[h]? with | some X => c.took h X | none => c); c.procs <+: c'.procs ∧ (Rooted c → Rooted c') := fun h => by
    cases e : c.procs[h]? with
    | none => exact z
    | some X =>
      refine ⟨List.prefix_refl _, fun r => ⟨r.1, fun y m => ?_⟩⟩
      simp only [CSt.took] at m; split at m
      · exact (List.mem_cons.1 m).elim (fun k => k ▸ r.1 X (List.mem_of_getElem? e)) (r.2 y)
      · exact r.2 y m
  cases q with
  | task p hd nm per sd =>
    cases a <;> try exact z
    refine ⟨List.prefix_append .., fun r => ⟨fun X m => ?_, fun y m => ?_⟩⟩
    · rcases List.mem_append.1 m with m | m
      · exact let ⟨d, k, e⟩ := r.1 X m; ⟨d, List.mem_cons_of_mem _ k, e⟩
      · exact ⟨_, List.mem_cons_self, by rw [List.mem_singleton.1 m]⟩
    · have old : y ∈ c.acts → ∃ d ∈ (obs D c (.task p hd nm per sd) (.hello ‹_› ‹_›)).draws, d.1 = y.1 := fun m =>
        let ⟨d, k, e⟩ := r.2 y m; ⟨d, List.mem_cons_of_mem _ k, e⟩
      simp only [obs, CSt.drew] at m; split at m
      · exact (List.mem_cons.1 m).elim (fun k => ⟨_, List.mem_cons_self, by rw [k]⟩) old
      · exact old m
  | copy h =>
    simp only [obs, CSt.image]
    cases e : c.procs[h]? with
    | none => exact z
    | some X =>
      refine ⟨List.prefix_append .., fun r => ⟨fun V m => ?_, r.2⟩⟩
      rcases List.mem_append.1 m with m | m
      · exact r.1 V m
      · rw [List.mem_singleton.1 m]; exact r.1 X (List.mem_of_getElem? e)
  | first | reply | handed | fin | request | «unseal» | phase | check | free => exact tg _
  | _ => exact z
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

theorem asks_imp {Q A : Type} {p p' : Q → Prop} (h : ∀ q, p q → p' q) {T : Prog Q A α} (a : Asks p T) : Asks p' T := by
  induction T with
  | ret x => trivial
  | ask q k ih => exact ⟨h q a.1, fun y => ih y (a.2 y)⟩
  | coin d k ih => exact fun y => ih y (a y)
theorem give_asks {p : RCmd K → Prop} : ∀ {m : List (RCmd K)}, (∀ q ∈ m, p q) → Asks p (give m)
  | [], _ => trivial
  | [q], h => ⟨h q List.mem_cons_self, fun _ => trivial⟩
  | q :: _ :: _, h => ⟨h q List.mem_cons_self, fun _ => give_asks fun x m => h x (List.mem_cons_of_mem _ m)⟩
theorem clear_aside (q : RCmd K) (h : Aside q) : Clear l ps q := by cases q <;> first | exact h.elim | exact fun _ e => e.elim nofun nofun
theorem clear_easy (q : RCmd K) (h : Easy q) : Clear l ps q := by cases q <;> first | exact h.elim | exact fun _ e => e.elim nofun nofun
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
theorem upA_map (T : RC α) (f : α → β) : (upA T).map f = upA (T.map f) := (upA_bind T fun a => .ret (f a)).symm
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
end Threshold.Moulin
