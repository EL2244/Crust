import Ogive.Proof.Three.HideChain
/-! # Three signers on the box of terms: Score -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front Terms Chains
variable {Γ : Setting} {α γ : Type} {G : Tb Γ} {β : Books Γ} {e : Extra Γ} {s : St Γ} {a : Rho × Mat} {i : Γ.Party} {d₁ : Hash}
namespace Scoring

theorem wbind {p : C Γ α} {f : α → C Γ γ} {Q : α → St Γ → Prop} {R : γ → St Γ → Prop} (h : Run G (p.via tr) s Q)
    (k : ∀ y s', Base G s' → ¬ s'.hit → Q y s' → Run G ((f y).via tr) s' R) : Run G ((p >>= f).via tr) s R := by
  rw [Common.via_bind]; exact run_bind h k
theorem run_bind' (p : Three.Code Γ α) (f : α → Three.Code Γ γ) : run (p >>= f) = run p >>= fun y => run (f y) := Common.via_bind ..
theorem kitted (pid : Hash) : Kitted (May β e) pid := fun _ => ⟨trivial, fun _ => ⟨trivial, trivial⟩⟩
theorem drawn (S places g) : Draws' (May β e) S places g := fun _ _ => ⟨⟨trivial, fun _ => .inr trivial⟩, trivial, fun _ => .inr trivial⟩
section
variable (v : Inv G β e s a) (bl : Blocks β e)
include v bl
theorem quiet {p : Three.Code Γ α} (m : Only (May β e) p) : Run G ((run p).via tr) s fun _ s' => Inv G β e s' a ∧ s.Later s' :=
  (run_run (A := a.2) v.guard bl m).mono fun _ _ _ _ k => ⟨v.mild k.2.1 k.2.2, k.2.2.later⟩
theorem digest' (x : Point .three Γ) (n : ∀ k pid X y, x ≠ .stream k pid X y) (n' : ∀ pid a K i sd, x ≠ .commit pid a K i sd) :
    Run G ((run (H x)).via tr) s fun y s' => Has G s' (atH x) y ∧ Inv G β e s' a ∧ s.Later s' :=
  (run_H v.guard bl x n n').mono fun _ _ _ _ k => ⟨k.1, v.mild k.2.1 k.2.2, k.2.2.later⟩
end

/-- The books after a Score. -/
theorem noted (t : Tidy late β e) (w : WiredLists G β e s a) {l k y z d₀ kits} (hl : β.lists (i, d₁) = some l) (hk : β.key = some k) (g : β.gave (i, d₁) = none)
    (hp : z.places = Hop.eval (outer G) (picks a.2 k.2 d₁ l z.coin (startOf β i d₁ (e.digs (i, d₁)).length) z.n))
    (hd : Has G s (atH (.stage d₀ z.n z.kit (z.places.map (·.2.2.ctilde)))) z.d) (hb : Before G e s (i, d₁) z d₀ (e.digs (i, d₁)).length)
    (hq : Has G s (atH (.asked (pbAt β (i, d₁) (β.stages (i, d₁)).length) y.rq)) y.pb) :
    WiredLists G (noteStage β i d₁ y) { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]), kits := kits } s a := by
  have dg := t.digests nofun
  have ps (x) : β.stages x <+: (noteStage β i d₁ y).stages x := prefix_update _ _ x
  have pd (x) : e.digs x <+: update e.digs (i, d₁) (e.digs (i, d₁) ++ [z]) x := prefix_update _ _ x
  have old (x) {j : ℕ} (h : j < (β.stages x).length) : ((noteStage β i d₁ y).stages x)[j]? = (β.stages x)[j]? :=
    (prefix_get (ps x) (List.getElem?_eq_getElem h)).trans (List.getElem?_eq_getElem h).symm
  have st (x : Γ.Party × Hash) {j : ℕ} (h : j ≤ (β.stages x).length) : startOf (noteStage β i d₁ y) x.1 x.2 j = startOf β x.1 x.2 j := by
    cases j
    · rfl
    · simp only [startOf]; rw [old x h]
  have pb (x : Γ.Party × Hash) {j : ℕ} (h : j ≤ (β.stages x).length) : pbAt (noteStage β i d₁ y) x j = pbAt β x j := by
    cases j
    · rfl
    · simp only [pbAt]; rw [old x h]
  refine ⟨w.lists, fun x l' k' j u m m' c => ?_, fun x j u c => ?_, fun x u c => ?_, fun x u c => ?_, w.masked⟩
  · have c' : (e.digs x)[j]? = some u ∨ x = (i, d₁) ∧ j = (e.digs (i, d₁)).length ∧ u = z := by
      by_cases q : x = (i, d₁)
      · subst q; dsimp only at c; rw [update_self] at c; exact (get_snoc c).imp_right fun r => ⟨rfl, r⟩
      · dsimp only at c; rw [update_of_ne q] at c; exact .inl c
    rcases c' with c' | ⟨rfl, rfl, rfl⟩
    · obtain ⟨p, d, q, r⟩ := w.digs x l' k' j u m m' c'
      refine ⟨by rw [st x (dg.length x ▸ (List.getElem?_eq_some_iff.1 c').1.le)]; exact p, d, q, ?_⟩
      cases j
      · exact r
      · obtain ⟨z', u', r⟩ := r; exact ⟨z', prefix_get (pd x) u', r⟩
    · obtain rfl : l' = l := Option.some.inj (m.symm.trans hl)
      obtain rfl : k' = k := Option.some.inj (m'.symm.trans hk)
      refine ⟨by rw [st (i, d₁) (dg.length _).le]; exact hp, d₀, hd, ?_⟩
      generalize (e.digs (i, d₁)).length = j at hb
      cases j
      · exact hb
      · obtain ⟨z', u', r⟩ := hb; exact ⟨z', prefix_get (pd _) u', r⟩
  · suffices Has G s (atH (.asked (pbAt (noteStage β i d₁ y) x j) u.rq)) u.pb by cases j <;> exact this
    have c' : (β.stages x)[j]? = some u ∨ x = (i, d₁) ∧ j = (β.stages (i, d₁)).length ∧ u = y := by
      by_cases q : x = (i, d₁)
      · subst q; simp only [noteStage, update_self] at c; exact (get_snoc c).imp_right fun r => ⟨rfl, r⟩
      · simp only [noteStage, update_of_ne q] at c; exact .inl c
    rcases c' with c' | ⟨rfl, rfl, rfl⟩
    · rw [pb x (List.getElem?_eq_some_iff.1 c').1.le]; exact has_pb w c'
    · rw [pb _ le_rfl]; exact hq
  · have q : x ≠ (i, d₁) := fun q => by subst q; cases g.symm.trans c
    have : (noteStage β i d₁ y).stages x = β.stages x := update_of_ne q _ _
    rw [this]; exact w.gave x u c
  · have q : x ≠ (i, d₁) := fun q => by subst q; cases (lbs_none dg g).symm.trans c
    dsimp only; rw [update_of_ne q]; exact w.lbs x u c

variable (t : Tidy late β e) (v : Inv G β e s a)
include t v
/-- The part on digests, from the coin, d₂ and the places. -/
theorem byDigest {l k P x₀ rq coin d₂ places} {nt : (Fin 3 → Ogive.Counts Γ) → Tables Γ → Books Γ} (hl : β.lists (i, d₁) = some l) (hk : β.key = some k)
    (hc : e.coined (i, d₁) = some coin) (hp : places = Hop.eval (outer G) (picks a.2 k.2 d₁ l coin (startOf β i d₁ (e.digs (i, d₁)).length) rq.sizes.1))
    (hr : match rq with
      | .first .. => e.digs (i, d₁) = [] ∧ Has G s (atH (.opened d₁ coin)) d₂ | .later .. => e.digs (i, d₁) ≠ [] | .release .. => False) :
    Run G ((scoreByDigest late a.2 β e i P l.pid k.1 x₀ d₁ rq coin d₂ places nt).via tr) s fun y s' => Inv G β e s' a ∧ s.Later s' ∧ ∃ o T told d d₀,
      y = some (o, T, nt o T, { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [⟨coin, told, rq.sizes.1, rq.sizes.2, places, d⟩]) }) ∧
      Has G s' (atH (.stage d₀ rq.sizes.1 rq.sizes.2 (places.map (·.2.2.ctilde)))) d ∧
      Before G e s' (i, d₁) ⟨coin, told, rq.sizes.1, rq.sizes.2, places, d⟩ d₀ (e.digs (i, d₁)).length := by
  have bl := blocks_of t.blocks
  have dg := t.digests nofun
  simp only [scoreByDigest]
  refine wbind (Q := fun y s' => Inv G β e s' a ∧ s.Later s' ∧ (e.digs (i, d₁) = [] → y.1 = none) ∧
    ∀ d, Before G e s' (i, d₁) ⟨coin, y.1, rq.sizes.1, rq.sizes.2, places, d⟩ y.2 (e.digs (i, d₁)).length) ?_ ?_
  · cases rq with
    | first n kit c => exact run_pure fun _ _ => ⟨v, .refl s, fun _ => rfl, fun d => by rw [hr.1]; exact hr.2⟩
    | release n told => exact hr.elim
    | later n kit told =>
      obtain ⟨j, len⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 hr)
      have hz := List.getElem?_eq_getElem (l := e.digs (i, d₁)) (i := j) (by omega)
      obtain ⟨y, hy⟩ := dig_stage dg hz
      generalize (e.digs (i, d₁))[j] = z at hz
      rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, ← dg.length, len, Nat.succ_sub_one, hy, hz]
      dsimp only
      rw [run_bind']
      refine wbind (quiet v bl (only_toldOf (kitted _))) fun c s₁ _ _ ⟨v₁, k₁⟩ => ?_
      rw [run_bind']
      refine wbind (digest' v₁ bl (.claim ..) nofun nofun) fun d₀ s₂ _ _ ⟨q, v₂, k₂⟩ => run_pure fun _ _ => ⟨v₂, k₁.trans k₂, fun x => (hr x).elim, fun d => ?_⟩
      exact ⟨z, hz, c, rfl, by rw [(dg.dig _ _ _ _ hy hz).2.2.1]; exact q⟩
  rintro ⟨told, d₀⟩ s₁ - - ⟨v₁, k₁, h₀, hb⟩
  refine wbind (digest' v₁ bl (.stage ..) nofun nofun) fun d s₂ b n ⟨q, v₂, k₂⟩ => ?_
  have lift {s₂ s₃ : St Γ} {y d₀} {j : ℕ} (h : Before G e s₂ (i, d₁) y d₀ j) (k : s₂.Later s₃) : Before G e s₃ (i, d₁) y d₀ j := by
    cases j
    · exact h.later k
    · obtain ⟨z, u, c, v, h⟩ := h; exact ⟨z, u, c, v, h.later k⟩
  rw [if_pos (sameStage b n t v₂.lists (y := ⟨coin, told, rq.sizes.1, rq.sizes.2, places, d⟩) hl hk hc h₀ hp q (lift (hb d) k₂))]
  refine wbind (quiet v₂ bl (only_own fun g _ => only_realO (fun _ _ => trivial) (drawn _ _ _))) fun o s₃ _ _ ⟨v₃, k₃⟩ => ?_
  rw [if_neg (by simp [late, plain])]
  refine wbind (quiet v₃ bl (only_bind (only_pieces (kitted _)) fun _ => only_bind (only_own fun g _ => only_stream ⟨trivial, fun _ => .inr trivial⟩) fun _ => trivial))
    fun T s₄ _ _ ⟨v₄, k₄⟩ => run_pure fun _ _ => ⟨v₄, k₁.trans (k₂.trans (k₃.trans k₄)), o, T, told, d, d₀, rfl, q.later (k₃.trans k₄), lift (hb d) (k₂.trans (k₃.trans k₄))⟩
theorem score_keeps {l k P x₀ rq} (f : e.Fine) (pre : Pre β e (.score i d₁ rq)) (hl : β.lists (i, d₁) = some l) (hk : β.key = some k) :
    Run G ((score late a.2 β e i P k.1 x₀ k.2 d₁ l rq).via tr) s fun y s' => ¬ y.2.2.odd ∧ (¬ y.2.2.lost → Inv G y.2.1 y.2.2 s' a) := by
  have bl := blocks_of t.blocks
  have dg := t.digests nofun
  obtain ⟨-, -, g, -, -, -, pre⟩ := pre
  simp only [score]
  refine wbind (Q := fun y s' => Inv G β e s' a ∧ e.coined (i, d₁) = some y.1 ∧ y.2.2.1 = startOf β i d₁ (e.digs (i, d₁)).length ∧
    y.2.2.2 = pbAt β (i, d₁) (β.stages (i, d₁)).length ∧ match rq with
      | .first .. => e.digs (i, d₁) = [] ∧ Has G s' (atH (.opened d₁ y.1)) y.2.1 | .later .. => e.digs (i, d₁) ≠ [] | .release .. => False) ?_ ?_
  · cases rq with
    | first n kit c =>
      have nil : e.digs (i, d₁) = [] := List.length_eq_zero_iff.1 (by rw [dg.length, pre.1]; rfl)
      rw [begin, run, Common.via_map, Common.via_map]
      exact run_map ((digest' v bl (.opened d₁ c) nofun nofun).mono fun _ _ _ _ k => ⟨k.2.1, pre.2, by rw [nil]; rfl, by rw [pre.1]; rfl, nil, k.1⟩)
    | release n told => exact pre.elim
    | later n kit told =>
      obtain ⟨y, hy, -⟩ := pre
      have ne : β.stages (i, d₁) ≠ [] := fun x => by simp [x] at hy
      obtain ⟨j, len⟩ := Nat.exists_eq_succ_of_ne_zero (mt List.length_eq_zero_iff.1 ne)
      have hy' : (β.stages (i, d₁))[j]? = some y := by rw [Option.mem_def, List.getLast?_eq_getElem?, len] at hy; exact hy
      rw [show (β.stages (i, d₁)).getLast? = some y from hy]
      refine run_pure fun _ _ => ⟨v, (t.lists.stage i d₁ l j y hl hy').2.2.2.2.1, ?_, ?_, fun x => ne (List.length_eq_zero_iff.1 (by rw [← dg.length, x]; rfl))⟩
      · rw [dg.length, len, startOf, hy']; rfl
      · rw [len, pbAt, hy']; rfl
  rintro ⟨coin, d₂, done, pb₀⟩ s₁ - - ⟨v₁, hc, rfl, rfl, hr⟩
  refine wbind (digest' v₁ bl (.asked ..) nofun nofun) fun pb s₂ _ _ ⟨hq, v₂, k₂⟩ => ?_
  refine wbind (run_open v₂.guard bl (only_picks (fun _ => ⟨trivial, nofun⟩) fun _ => ⟨trivial, nofun⟩)) fun places s₃ _ _ ⟨hp, g₃, m₃, _⟩ => ?_
  dsimp only
  rw [if_neg (by simp [late, plain])]
  refine wbind (byDigest t (v₂.mild g₃ m₃) hl hk hc hp ?_) ?_
  · cases rq
    exacts [⟨hr.1, hr.2.later (k₂.trans m₃.later)⟩, hr, hr]
  rintro _ s₄ - - ⟨v₄, k₄, o, T, told, d, d₀, rfl, hd, hb⟩
  have veil (x) : Only (May β e) (veils l.pid P d₂ places rq.sizes.2 x) := only_veils fun _ _ => ⟨trivial, fun _ => .inr trivial⟩
  refine wbind (quiet v₄ bl (veil _)) fun _ s₅ _ _ ⟨v₅, k₅⟩ => wbind (quiet v₅ bl (veil _)) fun _ s₆ _ _ ⟨v₆, k₆⟩ => run_pure fun _ _ => ⟨f.1, fun _ => ?_⟩
  have k' := k₅.trans k₆
  have hb' : Before G e s₆ (i, d₁) ⟨coin, told, rq.sizes.1, rq.sizes.2, places, d⟩ d₀ (e.digs (i, d₁)).length := by
    generalize (e.digs (i, d₁)).length = j at hb
    cases j
    · exact hb.later k'
    · obtain ⟨z, u, c, x, h⟩ := hb; exact ⟨z, u, c, x, h.later k'⟩
  exact ⟨v₆.guard.more .of_eq, fun h m => More.filed (β := β) (e := e) .of_eq (v₆.filed h m), v₆.blocks.congr,
    noted t v₆.lists hl hk g hp (hd.later k') hb' (hq.later (m₃.later.trans (k₄.trans k')))⟩
end Scoring
/-- **Score keeps the invariant.** -/
theorem keeps_scoring : Keeps scoring := fun Γ G a x₀ x β e s c f t pre _ v => by
  cases x <;> first | exact c.elim | skip
  simp only [step]; split
  · rename_i k l P hk hl
    exact Scoring.score_keeps t v f pre (at_iff.1 hl).1 hk
  · exact run_pure fun _ _ => ⟨f.1, fun _ => v⟩
end Ogive.Three.Proof.Hide
