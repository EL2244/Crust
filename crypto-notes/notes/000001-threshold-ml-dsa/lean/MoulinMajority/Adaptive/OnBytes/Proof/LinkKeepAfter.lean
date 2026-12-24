-- Counterpart under static corruption: `MoulinMajority.Proof.LinkKeepAfter`.
import MoulinMajority.Adaptive.OnBytes.Proof.LinkKeepStep
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' : Mach G} {l l₀ : Link G} {r : Broadcast G} {p : Private G} {c : ℕ}

theorem look_eq {y} (d : Does k g .look σ y σ') : σ' = σ ∧
    y = ((lt σ).runs.map (·.log.head?.elim .other (·.1.step)), (lt σ).stored.map fun y => (y.1, y.2.1)) :=
  ⟨Prod.ext d.1.1 (by rw [d.2]; simp [Watch.note, Watch.Places, Watch.Steps]), d.1.2⟩
theorem rid_cons {t : Task G} {past I} (h : (⟨t, past⟩ : Transcript G).sid = some I) : (⟨t, r :: past⟩ : Transcript G).sid = some I := by
  cases past with
  | nil => cases h
  | cons a past => rw [← h]; simp only [Transcript.sid, List.getLast?_cons_cons]
theorem Stepped'.fl {D went y} (S : Stepped' l D went σ.1.1 σ'.1.1 y) : fl σ' = fl σ := congrArg List.toFinset S.falls
theorem grows_step {D went y} (S : Stepped' l D went σ.1.1 σ'.1.1 y) (e : σ'.1.2 = σ.1.2) (firsts : σ.2.firsts ⊆ σ'.2.firsts)
    (seen : σ.2.seen ⊆ σ'.2.seen) (seeded : σ.2.seeded ⊆ σ'.2.seeded)
    (rid : ∀ e, l.runBelow = .inl e → ∀ a ∈ (wd σ).runs[e]?, D = ⟨a.transcript.task, r :: a.transcript.past⟩) : Grows s σ s σ' := by
  have e1 : sh σ' = sh σ := congrArg (·.1) e
  have e2 : lg σ' = lg σ := congrArg (·.2) e
  refine ⟨e2 ▸ fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => .inl m, fun _ _ m => m, e1 ▸ List.prefix_rfl,
    e1 ▸ List.prefix_rfl, e1 ▸ List.prefix_rfl, e1 ▸ List.prefix_rfl, e1 ▸ fun _ m => m, e1 ▸ fun _ m => m, firsts, seen, seeded,
    S.early.1, S.late.1, S.early.2.1, fun e a m => ?_, (S.fl ▸ fun _ m => m : fl σ ⊆ fl σ'), e1 ▸ List.prefix_rfl, e1 ▸ List.prefix_rfl, e2 ▸ fun _ m => m⟩
  by_cases c : l.runBelow = .inl e
  · obtain ⟨a', m', u, v⟩ := S.run e c a m
    refine ⟨a', m', u, ?_⟩
    rw [v]; split_ifs
    · rw [rid e c a m]; exact ⟨rfl, fun I => rid_cons⟩
    · exact ⟨rfl, fun _ h => h⟩
  · exact ⟨a, (S.early.2.2.2 e c).trans m, rfl, rfl, fun _ h => h⟩
theorem firm_step (F : Firm k g s σ) (h : Grows s σ s σ') (e : σ'.1.2 = σ.1.2) (flags : σ'.2.misplaced = false ∧ σ'.2.misstep = false)
    (seeded : σ'.2.seeded = σ.2.seeded) (zero : ∀ y ∈ (wd σ').committed, y.2 = 0)
    (firsts : ∀ y ∈ σ'.2.firsts, y ∈ σ.2.firsts ∨ FirstOk g s σ' y ∧ ∀ y' ∈ σ'.2.firsts, y'.1 = y.1 → y' = y)
    (seconds : ∀ y ∈ σ'.2.seconds, y ∈ σ.2.seconds ∨ y.1 < (wd σ').runs.length) (still : fl σ' = fl σ) (out : σ'.2.out = σ.2.out)
    (wides : ∀ w ∈ σ'.2.wides, w ∈ σ.2.wides ∨ w.2.1 ∈ σ.2.seeded ∧ (∀ o ∈ origins s, w.2.1 ∉ o.seeds) ∧
      ∃ y ∈ σ.2.firsts, y.1 = w.1 ∧ (sh σ).namesOf[w.2.1]? = some (some (k.host y.2.2.party))) : Firm k g s σ' := by
  rcases σ' with ⟨⟨z, w⟩, μ⟩; obtain rfl : w = σ.1.2 := e
  have u := F.fell
  refine F.grow h ⟨F.calm.1, flags⟩ (names := .inl ⟨rfl, seeded⟩) (firsts := firsts) (seconds := seconds) (zero := .inr zero) (fell := .inr
    ⟨u.wire.trans still.symm, still ▸ u.bears, still ▸ u.down, u.lens, u.shown, u.told, u.pairs, seeded ▸ u.names, ?_, fun w m => ?_⟩)
  · rw [out, seeded]; exact u.out
  · obtain ⟨a, b, y, my, c⟩ := (wides w m).elim (u.wides w) id
    exact ⟨seeded ▸ a, b, y, h.firsts my, c⟩
theorem Primed.replied (P : Primed k g s σ c l₀ l r p) (e : l₀.runBelow = .inl l₀.first) : Replied s l₀.first := fun b m f n => by
  obtain ⟨c', m'⟩ := List.mem_iff_getElem?.1 m
  have R := (P.inv.2 b m).2
  rcases u : b.runBelow with e' | e' <;> rw [u] at R
  · obtain rfl := P.inv.1.places c' c _ _ m' P.slot (by rw [u, R.1, f]; exact e.symm)
    rw [Option.some.inj (m'.symm.trans P.slot)]
  · obtain ⟨a, -, -, -, d, -⟩ := R; have := d.2.1; omega
variable (k g s σ σ') in
structure Left (l : Link G) (r : Broadcast G) (y : Response G) (D : Transcript G) (went : Prop) : Prop where
  (did : Stepped' l D went σ.1.1 σ'.1.1 y) (grows : Grows s (plus σ l r) s σ') (firm : Firm k g s σ') (digest : Digests g s σ' l D)
  (snap : Snap σ' l) (agreed : went → 3 ≤ l.n → ¬ Helper l.task l.party → Agreed σ' l) (late : l.runBelow.isRight → went ∧ passAt l.task ≤ l.n ∧ l.task.slots = 0)
  (head : D.past.head? = some r) (other : ∀ e, l.runBelow ≠ .inl e → σ'.2.seconds.lookup e = σ.2.seconds.lookup e)
  (own : ∀ e, l.runBelow = .inl e → e = l.first ∧ l.live = 0 ∧ l.attempts = 0 ∧ l.ditherSalt = (σ'.2.seconds.lookup e).elim [] (·.ditherSalt) ∧
    ((σ'.2.seconds.lookup e).isSome ↔ 2 ≤ l.n))
  (standing : l.party ∉ fl σ') (wides : ∀ e, l.runBelow ≠ .inl e → σ'.2.wides.lookup e = σ.2.wides.lookup e)
  (narrow : ∀ e, l.runBelow = .inl e → l.n < passAt l.task → l.wide = none ∧ σ'.2.wides.lookup e = none)
theorem Primed.step (fa : Facts) (ok : k.Ok) (x : ¬ Excused σ) (P : Primed k g s (plus σ l r) c l₀ l r p) {y}
    (d : Does k g (.step l r p) σ y σ') : ∃ D went, Left k g s σ σ' l r y D went := by
  have x' : ¬ Excused (plus σ l r) := x
  obtain ⟨pl, st⟩ := P.calm fa ok x' y
  have flags : σ'.2.misplaced = false ∧ σ'.2.misstep = false := d.2 ▸ note_calm (σ := σ) P.inv.1.calm pl st
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := P.same
  obtain ⟨⟨z2, mv⟩, μ⟩ := d
  have R := P.old.1.2; have F := P.inv.1
  rcases e : l₀.runBelow with e' | e' <;> rw [e] at R e1 <;> rw [e1] at mv <;> dsimp only [Sum.elim] at R mv
  · have M := P.made e
    obtain ⟨rfl, ⟨lv, -⟩, R⟩ := R
    obtain ⟨a, ma, W, b1, b2, b3, b4, b5, b6, b7, b8⟩ := R P.old.2
    obtain ⟨named, dd, v, mv⟩ := mv
    letI := Bad.of (fl σ)
    have S := fa.early G g l₀ l _ a r _ dd v _ y _ ok.1 M.ok M.seat ma W P.t_eq P.seat_eq e5 (e2.trans W.2.2.2.1)
      (e3.trans W.2.2.2.2.1) e1 (e4.trans lv) F.zero mv
    obtain ⟨w1, w2, w3, w4, w5, m, f, w6, w7, -, ⟨-, sp, ls, -⟩, -⟩ := W
    have dg : Digests g s (plus σ l r) l ⟨l₀.task, r :: a.transcript.past⟩ := P.chain a.transcript <| (Nat.eq_zero_or_pos l₀.n).imp
      (fun n => ⟨n, List.length_eq_zero_iff.1 (w3.trans n)⟩) fun n => (b3 n).2
    have rid : ∀ e, l.runBelow = .inl e → ∀ a' ∈ (wd (plus σ l r)).runs[e]?, (⟨l₀.task, r :: a.transcript.past⟩ : Transcript G) = ⟨a'.transcript.task, r :: a'.transcript.past⟩ := by
      intro e u a' m'; cases e1.symm.trans u; cases ma.symm.trans m'; rw [w1]
    have lt' : l₀.first < (wd σ').runs.length := S.early.2.2.1 ▸ (List.getElem?_eq_some_iff.1 ma).1
    simp only [Watch.note, e1, Sum.elim_inl] at μ
    have sf : fl σ' = fl (plus σ l r) := S.fl
    have sd : l.party ∉ fl σ' := sf ▸ P.seat_eq ▸ P.standing
    have fo : σ'.2.out = σ.2.out := by rw [μ]; split_ifs <;> rfl
    have fw : σ'.2.wides = l.wide.toList.map (l₀.first, ·, goesOn σ.1.1 l₀.first r p) ++ σ.2.wides := by rw [μ]; split_ifs <;> rfl
    have Wd := P.wide
    have wd1 : ∀ w ∈ σ'.2.wides, w ∈ σ.2.wides ∨ w.2.1 ∈ σ.2.seeded ∧ (∀ o ∈ origins s, w.2.1 ∉ o.seeds) ∧
        ∃ y ∈ σ.2.firsts, y.1 = w.1 ∧ (sh σ).namesOf[w.2.1]? = some (some (k.host y.2.2.party)) := fun w mw => by
      rw [fw] at mw
      refine (List.mem_append.1 mw).symm.imp_right fun mw => ?_
      split_ifs at Wd with u
      swap; · rw [Wd, b7] at mw; cases mw
      obtain ⟨x₀, ex, un, uo, ow⟩ := Wd
      rw [ex] at mw; obtain rfl := List.mem_singleton.1 mw
      obtain ⟨y, my, a1, a2, -⟩ := (b3 (by omega)).1
      exact ⟨un.1, uo, y, my, a1, by rw [show y.2.2.party = l.party from (congrArg (·.party) a2).trans P.seat_eq.symm]; exact ow⟩
    have wd2 : ∀ e, l.runBelow ≠ .inl e → σ'.2.wides.lookup e = σ.2.wides.lookup e := fun e' u => by
      rw [fw]; rcases l.wide with _ | x₀
      · rfl
      · exact (List.lookup_cons ..).trans (by rw [show (e' == l₀.first) = false from beq_false_of_ne fun v => u (by rw [v]; exact e1)]; rfl)
    have wd3 : ∀ e, l.runBelow = .inl e → l.n < passAt l.task → l.wide = none ∧ σ'.2.wides.lookup e = none := fun e' u n => by
      cases e1.symm.trans u
      rw [if_neg fun v => by revert n; rw [v.1]; revert v; cases l.task <;> simp [passAt]] at Wd
      have : l.wide = none := Wd.trans b7
      exact ⟨this, by rw [fw, this]; exact b8⟩
    have ag (h : Grows s (plus σ l r) s σ') (n : 1 ≤ l₀.n) (w : ∃ q, a.heard r { p with named := named } = some (.inr q)) (n3 : 3 ≤ l.n)
        (nh : ¬ Helper l.task l.party) : Agreed σ' l := by
      rw [P.t_eq, P.seat_eq] at nh
      refine Agreed.mono F h (P.snap (b3 n).1 n) (P.agreed (fun j mj cj => ?_) n)
      rcases Nat.lt_or_ge l₀.n 3 with n2 | n2
      · obtain ⟨q, w⟩ := w
        have mj' := (echo_sub sp (by rw [w3, show l₀.n = 2 by omega]) M.ok j).2 nh mj
        have fe : l₀.fields = l₀.task.rounds.getD a.transcript.past.length [] := by rw [Link.fields, if_pos w4, w3]
        exact (P.logged fa ok x' a (b3 n).1 (b3 n).2 w2 (fun y my => by rw [w7] at my; cases my; exact fe ▸ sp) _ w7 j (w2 ▸ mj')
          (((heard_open w6 w7).2 q w).2 j (w2 ▸ mj')) ((corrupt_of (fl σ)).symm ▸ cj)).1
      · exact b4 n2 nh j mj cj
    by_cases n1 : l.n = 1
    · rw [if_pos n1] at μ
      have f1 : σ'.2.firsts = (l₀.first, ridOf l.task r, l) :: σ.2.firsts := by rw [μ]
      have f2 : σ'.2.seconds = σ.2.seconds := by rw [μ]
      have h : Grows s (plus σ l r) s σ' := grows_step S z2 (f1 ▸ List.subset_cons_self ..) (by rw [μ, plus, if_pos n1])
        (by rewrite [μ]; exact fun _ m => m) rid
      obtain ⟨u1, u2, -⟩ := P.first (by omega)
      simp only [Watch.Steps, e1, Sum.elim_inl] at st
      obtain ⟨a₁, m₁, -, -, -, -, -, hd, -⟩ := st
      refine ⟨_, _, S, h, firm_step F h z2 flags (by rw [μ]; rfl) (S.zero F.zero) (fun y my => ?_) (fun y my => .inl (f2 ▸ my)) sf fo wd1, dg.mono h,
        ⟨_, f1 ▸ List.mem_cons_self .., P.first_eq.symm, rfl, rfl, rfl, rfl, rfl, .inl rfl⟩, fun _ n => by omega, by simp [e1], rfl,
        fun _ _ => by rw [f2], ?_, sd, wd2, wd3⟩
      · rw [f1] at my ⊢
        refine (List.mem_cons.1 my).symm.imp_right ?_
        rintro rfl
        refine ⟨⟨P.first_eq, P.replied e, ⟨r, rfl, u1.mono h⟩, ?_⟩, fun y' my' u => (List.mem_cons.1 my').resolve_right fun o => u2 y' o (u.trans P.first_eq.symm)⟩
        obtain ⟨a', m', -, v⟩ := S.run _ e1 a ma
        cases ma.symm.trans m₁
        refine ⟨a', m', ?_⟩
        rw [v.trans (if_pos (hd (by omega))), List.length_eq_zero_iff.1 (show a.transcript.past.length = 0 by omega), P.t_eq]; rfl
      · intro _ u; cases e1.symm.trans u
        refine ⟨P.first_eq.symm, e4.trans lv, e2.trans w4, ?_, ?_⟩ <;> rw [f2]
        exacts [(P.nu.1 (by omega)).trans b5, b6.trans (by omega)]
    have n0 : 1 ≤ l₀.n := by omega
    rw [if_neg n1] at μ
    have f1 : σ'.2.firsts = σ.2.firsts := by rw [μ]; split_ifs <;> rfl
    have h : Grows s (plus σ l r) s σ' := grows_step S z2 (f1 ▸ fun _ m => m)
      (by rw [μ, plus, if_neg n1]; split_ifs <;> exact fun _ m => m) (by rw [μ]; split_ifs <;> exact fun _ m => m) rid
    have f2 : σ'.2.seconds = if l.n = 2 then (l₀.first, l) :: σ.2.seconds else σ.2.seconds := by rw [μ]; split_ifs <;> rfl
    refine ⟨_, _, S, h, firm_step F h z2 flags (by rw [μ]; split_ifs <;> rfl) (S.zero F.zero) (fun y my => .inl (f1 ▸ my)) (fun y my => ?_) sf fo wd1,
      dg.mono h, (P.snap (b3 n0).1 n0).mono h, ag h n0, by simp [e1], rfl, fun e' u => ?_, ?_, sd, wd2, wd3⟩
    · rw [f2] at my; split_ifs at my
      exacts [(List.mem_cons.1 my).symm.imp_right fun u => by rw [u]; exact lt', .inl my]
    · rw [f2]; split_ifs
      exacts [by rw [List.lookup_cons, show (e' == l₀.first) = false from beq_false_of_ne fun v => u (by rw [v]; exact e1)], rfl]
    · intro _ u; cases e1.symm.trans u
      refine ⟨P.first_eq.symm, e4.trans lv, e2.trans w4, ?_⟩
      rw [f2]; split_ifs with n2
      · simp [n2]
      · exact ⟨(P.nu.1 n2).trans b5, b6.trans (by omega)⟩
  · obtain ⟨a, ma, b1, b2, b3, b4, b5, b6, b7, b8⟩ := R
    have S := fa.late G g l₀ l _ a r p _ y _ ma b1 b3.1 (digest_len b3).1 b5 (digest_len b3).2 b6
      (fun u => by simpa [P.old.2] using (b7 u).2.2.1) (b8 P.old.2) P.t_eq P.seat_eq e5 e2 e3 e1 e4 mv
    have n0 := b3.2.1
    simp only [Watch.note, e1, Sum.elim_inr] at μ
    have h : Grows s (plus σ l r) s σ' := grows_step (r := r) S z2 (by rewrite [μ]; exact fun _ m => m)
      (by rewrite [μ, plus, if_neg (by omega)]; exact fun _ m => m) (by rewrite [μ]; exact fun _ m => m) (by simp [e1])
    exact ⟨_, _, S, h, firm_step F h z2 flags (by rw [μ]; rfl) (S.zero F.zero) (fun y my => .inl (by rwa [μ] at my))
      (fun y my => .inl (by rwa [μ] at my)) S.fl (by rw [μ]; rfl) (fun y my => .inl (by rwa [μ] at my)), (P.chain a.transcript (.inr b3)).mono h, (P.snap b2 n0).mono h,
      fun _ _ _ => Agreed.mono F h (P.snap b2 n0) (P.agreed b4 n0), fun _ => ⟨trivial, P.t_eq ▸ ⟨by omega, b5.2⟩⟩, rfl, fun _ _ => by rw [μ], by simp [e1],
      (S.fl : fl σ' = fl (plus σ l r)) ▸ P.seat_eq ▸ P.standing, fun _ _ => by rw [μ], by simp [e1]⟩
end MoulinMajority.Adaptive.OnBytes.Linking.Keep
