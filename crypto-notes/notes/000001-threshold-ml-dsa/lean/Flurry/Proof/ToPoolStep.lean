import Flurry.Proof.ToPoolLogic
import Common.Dist
import Common.Tools.Mean
import Common.Basic
import Common.MLDSA
import Common.Prog
import Common.Oracle
import Common.Laws
/-! # A relation that the parts of two codes keep is kept by each step of the guarded codes -/
noncomputable section
open Common
namespace Flurry.ToPool
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Z Z' σ σ' τ τ' α β : Type} {V : Z → Type} {V' : Z' → Type}

/-- Each part keeps the relation at the public state m, and Reveal carries it to the state that it leaves. -/
structure Parts (h : Kernel V τ) (h' : Kernel V' τ') (c : Code G σ V) (c' : Code G σ' V')
    (Rel : Mem G → σ × τ → σ' × τ' → Prop) : Prop where
  grow : ∀ m m' s t, m.opened ⊆ m'.opened → m.revealed ⊆ m'.revealed → Rel m s t → Rel m' s t
  hashH : ∀ m x s t, Rel m s t → ∃ v, run h (c.g x s.1) s.2 = .pure (v, s.2) ∧ run h' (c'.g x t.1) t.2 = .pure (v, t.2)
  hashF : ∀ m y s t, Rel m s t → ∃ v, run h (c.h y s.1) s.2 = .pure (v, s.2) ∧ run h' (c'.h y t.1) t.2 = .pure (v, t.2)
  note : ∀ m x d s t, Rel m s t → Rel m (c.note x d s.1, s.2) (c'.note x d t.1, t.2)
  offer : ∀ m grp i, Le h h' (Rel m) (c.offer m grp i) (c'.offer m grp i) fun _ => Rel m
  «open» : ∀ m o k, Le h h' (Rel m) (c.open m o k) (c'.open m o k) fun _ => Rel m
  keep : ∀ m κ k r g u, Le h h' (Rel m) (c.keep m κ k r g u) (c'.keep m κ k r g u) fun _ => Rel m
  enter : ∀ m κ k r g u v, Le h h' (Rel m) (c.enter m κ k r g u v) (c'.enter m κ k r g u v) fun _ => Rel m
  commit : ∀ m k, Le h h' (Rel m) (c.commit m k) (c'.commit m k) fun _ => Rel m
  reveal : ∀ m κ n k d a msg (ct : Request G), m.Inv → m.keys κ = some k → ct.kid = k.kid → k.i ∈ ct.S → ¬ m.Bound ct k.i →
    Le h h' (Rel m) (c.reveal m n k a ct) (c'.reveal m n k a ct) fun o =>
      Rel (o.elim m fun _ => m.afterReveal κ n k d a msg ct)
  answer : ∀ m n k a ct g e b, Le h h' (Rel m) (c.answer m n k a ct g e b) (c'.answer m n k a ct g e b) fun _ => Rel m
  give : ∀ m k j x, Le h h' (Rel m) (c.give m k j x) (c'.give m k j x) fun _ => Rel m
  take : ∀ m k j x tag, Le h h' (Rel m) ((guard c).take m k j x tag) ((guard c').take m k j x tag) fun _ => Rel m
variable {h : Kernel V τ} {h' : Kernel V' τ'} {c : Code G σ V} {c' : Code G σ' V'} {Rel : Mem G → σ × τ → σ' × τ' → Prop}
  (P : Parts h h' c c' Rel) (m : Mem G)
include P
theorem Parts.callH (x : GIn G) : Le h h' (Rel m) ((guard c).callG x) ((guard c').callG x) fun _ => Rel m := fun s t r F F' hF => by
  obtain ⟨v, e, e'⟩ := P.hashH m x s t r
  show mean (run h (_ <$> c.g x s.1) s.2) _ ≤ mean (run h' (_ <$> c'.g x t.1) t.2) _
  rw [run_map, run_map, e, e', mean_map, mean_map, mean_pure, mean_pure]
  refine hF _ _ _ ?_
  dsimp only
  cases mark x v with
  | none => exact r
  | some d => exact P.note m _ d s t r
theorem Parts.callF (y : Bytes) :
    Le h h' (Rel m) (liftM ((guard c).callH y)) (liftM ((guard c').callH y)) fun _ => Rel m := fun s t r F F' hF => by
  obtain ⟨v, e, e'⟩ := P.hashF m y s t r
  rw [after, after, lift_run, lift_run]
  show mean (run h (_ <$> _ <$> c.h y s.1) s.2) _ ≤ mean (run h' (_ <$> _ <$> c'.h y t.1) t.2) _
  rw [run_map, run_map, run_map, run_map, e, e', mean_map, mean_map, mean_map, mean_map, mean_pure, mean_pure]
  exact hF _ _ _ (P.note m _ _ s t r)
omit P in
theorem lift_muOf (c : Code G σ V) (pk msg : Bytes) : (liftM (muOf c.callH pk msg) : Act σ V Bytes) =
    liftM (c.callH pk) >>= fun o => liftM (c.callH (take 64 o ++ msg)) >>= fun o' => pure (take 64 o') := by
  simp only [muOf, liftM_bind, liftM_pure]
theorem Parts.pads (S : Finset (Party G)) (st sd d) :
    Le h h' (Rel m) ((guard c).pads S st sd d) ((guard c').pads S st sd d) fun _ => Rel m :=
  .each fun _ => .ite _ ((P.callH m _).bind (fun _ => .test _ (fun _ => .pure _ fun _ _ r => r) fun _ _ r => r) fun _ _ r => r)
    (.pure _ fun _ _ r => r)
theorem Parts.inner (hm : m.Inv) (rho : Rho) (A : Mat) (x : Call G) :
    Le h h' (Rel m) (inner (guard c) rho A m x) (inner (guard c') rho A m x) fun o => Rel (o.elim (m.refused x) (·.2)) := by
  have same {m' : Mem G} (e : m'.opened = m.opened) (e' : m'.revealed = m.revealed) : ∀ s t, Rel m s t → Rel m' s t :=
    fun s t => P.grow m m' s t (e ▸ fun _ h => h) (e' ▸ fun _ h => h)
  have stay : ∀ s t, Rel m s t → Rel m s t := fun _ _ r => r
  cases x with
  | g x =>
    intro s t r F F' hF
    obtain ⟨v, e, e'⟩ := P.hashH m x s t r
    show mean (run h (_ <$> c.g x s.1) s.2) _ ≤ mean (run h' (_ <$> c'.g x t.1) t.2) _
    rw [run_map, run_map, e, e', mean_map, mean_map, mean_pure, mean_pure]
    exact hF _ _ _ r
  | h y =>
    intro s t r F F' hF
    obtain ⟨v, e, e'⟩ := P.hashF m y s t r
    show mean (run h (_ <$> c.h y s.1) s.2) _ ≤ mean (run h' (_ <$> c'.h y t.1) t.2) _
    rw [run_map, run_map, e, e', mean_map, mean_map, mean_pure, mean_pure]
    exact hF _ _ _ r
  | name i p => exact .pure _ (same rfl rfl)
  | peek => exact .pure _ stay
  | offer grp i => exact .test _ (fun _ => (P.offer m grp i).bind (fun _ => .pure _ (same rfl rfl)) stay) stay
  | «open» o e sum =>
    refine .need _ (fun a _ => .test _ (fun _ => (P.callH m _).bind (fun kid => Le.bind (Mid := fun _ => Rel m) ?_
      (fun _ => .pure _ fun s t => P.grow m _ s t (List.subset_cons_self _ _) fun _ h => h) stay) stay) stay) stay
    exact .test _ (fun _ => P.open m o _) stay
  | finish κ sp sum =>
    refine .need _ (fun k _ => ?_) stay
    cases k.done with
    | some d => exact .pure _ stay
    | none =>
      exact (P.pads m _ _ _ _).bind (fun _ => (Le.map _ (P.callH m _)).bind
        (fun _ => (P.keep m _ _ _ _ _).bind (fun _ => .pure _ (same rfl rfl)) stay) stay) stay
  | agree κ j =>
    exact .need _ (fun k _ => .test _ (fun _ => (P.give m k j _).bind (fun _ => .pure _ (same rfl rfl)) stay) stay) stay
  | vouch κ => exact .need _ (fun _ _ => .need _ (fun _ _ => .test _ (fun _ => .pure _ (same rfl rfl)) stay) stay) stay
  | check κ tag =>
    exact .need _ (fun k _ => .need _ (fun _ _ => .test _ (fun _ => (Le.each fun j => .ite _ (P.take m k j _ _) (.pure _ stay)).bind
      (fun _ => .test _ (fun _ => .pure _ (same rfl rfl)) stay) stay) stay) stay) stay
  | commit κ => exact .need _ (fun k _ => (P.commit m k).bind (fun _ => .pure _ (same rfl rfl)) stay) stay
  | reveal κ n salt S L sum msg =>
    refine .need _ (fun k hk => .need _ (fun d _ => .need _ (fun a _ => .test _ (fun ok => ?_) stay) stay) stay) stay
    refine Le.bind (Mid := fun _ => Rel m) ?_ (fun mu => Le.bind
      (Mid := fun o => Rel (o.elim m fun _ => m.afterReveal κ n k d.1 a msg ⟨k.kid, mu, salt, S, L, sum⟩)) ?_
      (fun _ => .pure _ fun _ _ r => r) stay) stay
    · rw [lift_muOf, lift_muOf]
      exact (P.callF m _).bind (fun _ => (P.callF m _).bind (fun _ => .pure _ stay) stay) stay
    · exact .test _ (fun nb => P.reveal m κ n k d.1 a msg _ hm hk rfl ok.2.2.2.1 nb) stay
  | answer n sd =>
    have gone : ∀ s t, Rel m s t → Rel (m.refused (.answer n sd)) s t :=
      same (by rw [Mem.refused]; split_ifs <;> rfl) (by rw [Mem.refused]; split_ifs <;> rfl)
    exact .need _ (fun a _ => .need _ (fun ct _ => .need _ (fun k _ => (P.pads m _ _ _ _).bind
      (fun _ => (Le.map _ (P.callH m _)).bind (fun _ => (P.callF m _).bind (fun _ => (P.callF m _).bind
        (fun _ => (P.callH m _).bind (fun _ => (P.answer m _ _ _ _ _ _ _).bind (fun _ => .pure _ (same rfl rfl)) gone) gone)
        gone) gone) gone) gone) gone) gone) gone
  | enter grp i r ds sum v =>
    refine .test _ (fun _ => (Le.map _ (P.callH m _)).bind (fun w => Le.bind (Mid := fun _ => Rel m) ?_
      (fun _ => .pure _ (same rfl rfl)) stay) stay) stay
    exact .test _ (fun _ => (P.enter m _ _ _ _ _ _).bind (fun _ => .test _ (fun _ => .pure _ stay) stay) stay) stay
  | give κ j nu γ =>
    exact .need _ (fun k _ => .test _ (fun _ => (P.give m k j _).bind (fun _ => .pure _ (same rfl rfl)) stay) stay) stay
  | take κ J γ tag =>
    exact .need _ (fun k _ => .need _ (fun nu _ => (Le.each fun j => .ite _ (P.take m k j _ _) (.pure _ stay)).bind
      (fun _ => .pure _ (same rfl rfl)) stay) stay) stay
omit P in
theorem Le.lift_bind {Pre : σ × τ → σ' × τ' → Prop} {p : StateT σ (Prog Z V) β} {p' : StateT σ' (Prog Z' V') β}
    {f : β → StateT σ (Prog Z V) α} {f' : β → StateT σ' (Prog Z' V') α}
    (hp : Le h h' Pre (liftM p) (liftM p') fun _ => Pre) (hf : ∀ b, Le h h' Pre (liftM (f b)) (liftM (f' b)) fun _ => Pre) :
    Le h h' Pre (liftM (p >>= f)) (liftM (p' >>= f')) fun _ => Pre := by
  rw [liftM_bind, liftM_bind]; exact hp.bind hf fun _ _ r => r
omit P in
theorem Le.lift_pure {Pre : σ × τ → σ' × τ' → Prop} (a : α) :
    Le h h' Pre (liftM (Pure.pure a : StateT σ (Prog Z V) α)) (liftM (Pure.pure a : StateT σ' (Prog Z' V') α)) fun _ => Pre := by
  rw [liftM_pure, liftM_pure]; exact .pure _ fun _ _ r => r
theorem Parts.recompute (k : PK) (msg : Bytes) (sg : Sig) : Le h h' (Rel m) (liftM (recompute (guard c).callH k msg sg))
    (liftM (recompute (guard c').callH k msg sg)) fun _ => Rel m := by
  unfold Common.recompute digest
  exact .lift_bind (.lift_bind (P.callF m _) fun _ => .lift_bind (P.callF m _) fun _ => .lift_pure _)
    fun _ => .lift_bind (P.callF m _) fun _ => .lift_pure _
omit P in
/-- The verdict and the values that the last check hands to W. -/
def verdict (c : Code G σ V) (A : Mat) (rho : Rho) (f : Forgery G) : StateT σ (Prog Z V) (Prop × Read) := do
  let ok ← verify c.callH f.pk f.msg f.sig; let x ← recompute c.callH f.pk f.msg f.sig
  pure (ok ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A), x)
omit P in
theorem reading_eq (c : Code G σ V) (A : Mat) (W : Forgery G → Prop → Read → Mem G → σ → Prop) (rho : Rho) (f : Forgery G)
    (s : σ) : reading c A W rho f s = (fun r => (W f r.1.1 r.1.2, r.2)) <$> verdict c A rho f s := by
  have : reading c A W rho f = (fun y => W f y.1 y.2) <$> verdict c A rho f := by
    simp only [reading, verdict, _root_.map_bind, LawfulApplicative.map_pure]
  rw [this]; exact StateT.run_map _ _ s
theorem Parts.reading (A : Mat) {W : Forgery G → Prop → Read → Mem G → σ → Prop}
    {W' : Forgery G → Prop → Read → Mem G → σ' → Prop} (rho : Rho) (f : Forgery G) (s : σ × τ) (t : σ' × τ') (r : Rel m s t)
    (hW : ∀ ok x s t, Rel m s t → W f ok x m s.1 → W' f ok x m t.1) :
    mean (run h (reading (guard c) A W rho f s.1) s.2) (fun y => ind (y.1.1 m y.1.2)) ≤
      mean (run h' (reading (guard c') A W' rho f t.1) t.2) fun y => ind (y.1.1 m y.1.2) := by
  have key : Le h h' (Rel m) (liftM (verdict (guard c) A rho f)) (liftM (verdict (guard c') A rho f)) fun _ => Rel m := by
    unfold verdict verify
    refine .lift_bind (.lift_bind (P.recompute m _ _ _) ?_) fun _ => .lift_bind (P.recompute m _ _ _) fun _ => .lift_pure _
    rintro ⟨mu, w1, e⟩
    exact .lift_bind (P.callF m _) fun _ => .lift_pure _
  have := key s t r (fun o s => o.elim 0 fun y => ind (W f y.1 y.2 m s.1)) (fun o t => o.elim 0 fun y => ind (W' f y.1 y.2 m t.1))
    (by rintro (_ | y) s t r; exacts [le_rfl, ind_mono (hW y.1 y.2 s t r)])
  rw [after, after, lift_run, lift_run, run_map, run_map, mean_map, mean_map] at this
  rw [reading_eq, reading_eq, run_map, run_map, mean_map, mean_map]
  exact this
omit P in
theorem run_leaves {E : α → Prop} {p : Prog Z V α} (e : Leaves E p) (t : τ) : ∀ r ∈ (run h p t).support, E r.1 := by
  induction p generalizing t with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact e
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (e b) t a hb
  | ask z k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b.1 (e b.1) b.2 a hb
omit P in
/-- The adversary's calls and the last check, with the code's calls answered by h. -/
def runs (h : Kernel V τ) (c : Code G σ V) (rho : Rho) (A : Mat) : Kernel (Call.Reply (G := G)) ((Mem G × σ) × τ) :=
  served h fun x => (step c rho A x).run
omit P in
def closes (h : Kernel V τ) (c : Code G σ V) (A : Mat) (W : Forgery G → Prop → Read → Mem G → σ → Prop) (rho : Rho)
    (f : Forgery G) (s : (Mem G × σ) × τ) : ℝ≥0∞ :=
  mean (run h (reading c A W rho f s.1.2) s.2) fun r => ind (r.1.1 s.1.1 r.1.2)
theorem Parts.worth_le {I : Mem G → Prop} (hI : Lasting I) (rho : Rho) (A : Mat)
    {W : Forgery G → Prop → Read → Mem G → σ → Prop} {W' : Forgery G → Prop → Read → Mem G → σ' → Prop}
    (hW : ∀ f m ok x s t, Rel m s t → W f ok x m s.1 → W' f ok x m t.1) (p : Prog (Call G) Call.Reply (Forgery G))
    (s : σ × τ) (t : σ' × τ') (r : Rel .empty s t) :
    worth (runs h (guard c) rho A) (closes h (guard c) A W rho) p ((.empty, s.1), s.2) ≤
      worth (runs h' (guard c') rho A) (closes h' (guard c') A W' rho) p ((.empty, t.1), t.2) := by
  refine worth_le_of_rel (fun a b => a.1.1 = b.1.1 ∧ I a.1.1 ∧ Rel a.1.1 (a.1.2, a.2) (b.1.2, b.2)) ?_ ?_ p _ _
    ⟨rfl, hI.start, r⟩
  · rintro f ⟨⟨m, s⟩, u⟩ ⟨⟨_, t⟩, u'⟩ ⟨rfl, -, r⟩
    exact P.reading m A rho f (s, u) (t, u') r (hW f m)
  · rintro x ⟨⟨m, s⟩, u⟩ ⟨⟨_, t⟩, u'⟩ F F' ⟨rfl, i, r⟩ hF
    rw [runs, runs, served, served, mean_map, mean_map]
    rw [mean_congr _ (g' := fun y => if I y.1.2.1 then F (y.1.1, y.1.2, y.2) else 0) fun y hy =>
      (if_pos (run_leaves (hI.step _ _ _ c rho A x (m, s) i) u y hy)).symm]
    dsimp only
    rw [step_run, step_run, run_map, run_map, mean_map, mean_map]
    refine P.inner m (hI.inv m i) rho A x (s, u) (t, u') r
      (fun o s' => if I (o.elim (m.refused x) (·.2)) then F (o.map (·.1), (o.elim (m.refused x) (·.2), s'.1), s'.2) else 0)
      (fun o t' => F' (o.map (·.1), (o.elim (m.refused x) (·.2), t'.1), t'.2)) fun o s' t' r' => ?_
    split_ifs with i'
    exacts [hF _ _ _ ⟨rfl, i', r'⟩, zero_le]
omit P in
theorem worth_still (g : (z : Z) → V z) (c : Code G σ V) (rho : Rho) (A : Mat)
    (W : Forgery G → Prop → Read → Mem G → σ → Prop) (p : Prog (Call G) Call.Reply (Forgery G)) (s : Mem G × σ) :
    worth (atFixed g c rho A) (ends g c A W rho) p s = worth (runs (still g) c rho A) (closes (still g) c A W rho) p (s, ()) := by
  refine worth_eq_of_rel (fun a b => a = b.1) ?_ ?_ p _ _ rfl
  · rintro f _ ⟨s, u⟩ rfl
    rw [closes, run_still, mean_map]; rfl
  · rintro x _ ⟨s, u⟩ F F' rfl hF
    rw [runs, served, mean_map, run_still, mean_map]
    exact congrArg _ (funext fun y => hF _ _ _ rfl)
end Flurry.ToPool
