import Cost.Proof.Range.SeedDesk
/-! # Kept values and shares of seeds -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Range.Seeds
open Classical Common RangeKeys Val Cost.Mldsa Cost.Ladder Finset Function
open ShortLived (Row rows)
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth below)
open Data (code)
open Cost.Nilas (ex_if ex_then ex_opt ex_pure size_fn size_nat code_pair code_some code_of_sized sized_of_code)
open Cost.Short (ev_fst ev_up ev_both ev_at ev_sf)
open RangeKeys.Sampler (Blocks dealing)
open Circuit Shape
variable {F : Form} {V : View F} {K : Keying V.G} {k : ℕ} {α β : Type}

def setAt : ℕ → Code | 0 => .pair .fst (.comp .snd .snd) | j + 1 => .pair (.comp .fst .snd) (.comp (setAt j) (.pair .fst (.comp .snd .snd)))
def putAt : ℕ → Val → Val → Val | 0, a, w => pair a w.snd | j + 1, a, w => pair w.fst (putAt j a w.snd)
instance : Sized (setAt 2) 40 := ⟨by decide⟩
instance : Sized (setAt 3) 40 := ⟨by decide⟩
instance : Sized (setAt 4) 50 := ⟨by decide⟩
theorem grid_made (f k : ℕ) (hf : f ≤ 42) (hk : k ≤ 17) : Made 200 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) u,
    Ex lib 0 P u (sample (unif (Fin f → Fin k → Fq))) (table (nums k)) c 200000 := by
  have := sized_num hf; have := sized_num hk
  apply Exists.intro
  refine ⟨fun Q R P u => ?_, ?_⟩
  · have := up_of hf lib; have := up_of hk lib
    exact (inferInstance : Ex lib 0 P u (sample (unif (Fin f → Fin k → Fq))) (table (table (sized _))) _ _).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem line_made (k : ℕ) (hk : k ≤ 17) : Made 100 fun c => ∀ (Q : Type) (R : Q → Type) (P : Port Q R) u, Ex lib 0 P u (sample (unif (Fin k → Fq))) (nums k) c 5000 := by
  have := sized_num hk
  apply Exists.intro
  refine ⟨fun Q R P u => ?_, ?_⟩
  · have := up_of hk lib
    exact (inferInstance : Ex lib 0 P u (sample (unif (Fin k → Fq))) (table (sized _)) _ _).mono (fun _ _ => id) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)
theorem ex_val {Q γ : Type} {R : Q → Type} {J : Port Q R} {p : γ → Prop} {l : PMF (Subtype p)} {r : Rep γ} {v c n} (h : Ex lib 0 J v (sample (l.map Subtype.val)) r c n) :
    Ex lib 0 J v (sample l) (fun b => r b.1) c n := by
  have d := l.support_nonempty.some
  let g (a : γ) : Subtype p := if e : p a then ⟨a, e⟩ else d
  have one := (Sim.under (good := fun _ _ => True) (fun _ _ _ _ => trivial) (T := p) h.out fun b hb => by
    obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb; exact a.2).left g (P' := fun a y j => r a.1 y.1 ∧ y.2 + j ≤ n) fun a y j u => by
      simp only [g, dif_pos u.2]; exact u.1
  exact Ex.alike (p' := sample (l.map Subtype.val) >>= fun a => pure (g a)) (Alike.map l Subtype.val fun b _ => by
    change Alike (Prog.ret b) (Prog.ret (g b.1)); rw [show g b.1 = b from dif_pos b.2]) ⟨one⟩
theorem pair_size {x : Pair} (h : Little 24 x) : (code x).size ≤ 70403 := by
  have := size_fn h.1; have := size_fn h.2; change (code x.1).size + (code x.2).size + 1 ≤ _; omega
theorem maybe_put [Data α] [Faithful α] [DecidableEq α] {r : Rep β} {f : α → Option β} {t u : Val} {x : α} {y : β} (h : table (maybe r) f t) (h' : r y u) :
    table (maybe r) (update f x (some y)) (t.put (code x).path (pair (num 1) u)) := Nilas.Core.table_put h (show maybe r (some y) (pair (num 1) u) from ⟨rfl, h'⟩)
variable [Roomy F] {J : Port (Move V.G ⊕ Draw V.G) (Two Move.Reply (Answer (Y V k)))} {Z : Fixed K k} {v : Val} {c kc : Code} {n m : ℕ}
abbrev seedCode (V : View F) (kc : Code) : Code := keptCode (.comp .fst (.comp .snd .snd)) (setAt 2) kc (grid_made V.G.f 17 few le_rfl).code
theorem does_seed {e : Label V.G} (h : run lib kc v = pure (code e, m)) :
    Does J (At Z) v (still (Full.own (.seed e))) (table (nums 17)) (seedCode V kc) (2 * m + 203000) 0 :=
  (does_kept (.seed e) nofun (tbl := fun w => w.snd.snd.fst) (put := putAt 2) h (size_label e) (fun _ => ⟨_, by decide, rfl⟩) (fun _ _ => ⟨_, by decide, rfl⟩)
    (fun s w p => p.2.2.1 e) (fun s w x u p a => ⟨p.1, p.2.1, by
      have := maybe_put (x := e) p.2.2.1 a
      refine fun e' => (congrArg (maybe _ · _) ?_).mp (this e')
      by_cases z : e' = e
      · subst z; exact (update_self ..).trans (update_self (Full.Own.seed e') _ s.2).symm
      · exact (update_of_ne z ..).trans (update_of_ne (a := Full.Own.seed e') (fun w => z (Full.Own.seed.inj w)) _ s.2).symm,
      fun y => (congrArg (maybe _ · _) (update_of_ne (show Full.Own.mask y.1 y.2 ≠ .seed e from nofun) ..)).mpr (p.2.2.2.1 y),
      fun y => (congrArg (maybe _ · _) (update_of_ne (show Full.Own.bits y.1 y.2 ≠ .seed e from nofun) ..)).mpr (p.2.2.2.2.1 y), p.2.2.2.2.2⟩)
    (fun _ _ => rfl) fun _ _ _ => (grid_made _ 17 few le_rfl).spec _ _ _ _).le (by omega) le_rfl
abbrev maskCode (V : View F) (hk : k ≤ 17) (kc : Code) : Code := keptCode (.comp .fst (.comp .snd (.comp .snd .snd))) (setAt 3) kc (grid_made V.G.f k few hk).code
theorem does_mask (hk : k ≤ 17) {y : Fin F.U × Fin F.N} (h : run lib kc v = pure (code y, m)) :
    Does J (At Z) v (still (Full.own (.mask y.1 y.2))) (table (nums k)) (maskCode V hk kc) (2 * m + 203000) 0 :=
  (does_kept (.mask y.1 y.2) nofun (tbl := fun w => w.snd.snd.snd.fst) (put := putAt 3) h (size_pair y) (fun _ => ⟨_, by decide, rfl⟩) (fun _ _ => ⟨_, by decide, rfl⟩)
    (fun s w p => p.2.2.2.1 y) (fun s w x u p a => ⟨p.1, p.2.1,
      fun e => (congrArg (maybe _ · _) (update_of_ne (show Full.Own.seed e ≠ .mask y.1 y.2 from nofun) ..)).mpr (p.2.2.1 e), by
      have := maybe_put (x := y) p.2.2.2.1 a
      refine fun e' => (congrArg (maybe _ · _) ?_).mp (this e')
      by_cases z : e' = y
      · subst z; exact (update_self ..).trans (update_self (Full.Own.mask e'.1 e'.2) _ s.2).symm
      · exact (update_of_ne z ..).trans (update_of_ne (a := Full.Own.mask e'.1 e'.2) (fun w => z (Prod.ext (Full.Own.mask.inj w).1 (Full.Own.mask.inj w).2)) _ s.2).symm,
      fun e => (congrArg (maybe _ · _) (update_of_ne (show Full.Own.bits e.1 e.2 ≠ .mask y.1 y.2 from nofun) ..)).mpr (p.2.2.2.2.1 e), p.2.2.2.2.2⟩)
    (fun _ _ => rfl) fun _ _ _ => (grid_made _ k few hk).spec _ _ _ _).le (by omega) le_rfl
/-- The code `c` draws blocks from the tables. -/
def Backs (Z : Fixed K k) (c : Code) : Prop := ∀ (Q : Type) (R : Q → Type) (J : Port Q R) (e : Label V.G) x w, Z.tabs w → Little 24 x →
  Ex lib 0 J (pair w (code (e.2.2, x))) (sample ((Full.Own.law (X := Y V k) (.bits e x)).map Subtype.val)) (asCode (α := Blocks)) c (2 ^ 38)
abbrev deskEnd : Code := .comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))
/-- On the code of (a label, a vector). -/
abbrev bitsCode (c : Code) : Code := keptCode (.comp .fst (.comp .snd (.comp .snd (.comp .snd .snd)))) (setAt 4) .id
  (.comp c (.pair (.comp deskEnd .snd) (.pair (.comp .snd (.comp .snd (.comp .fst .fst))) (.comp .snd .fst))))
theorem does_bits (hc : Backs Z c) (e : Label V.G) {x : Pair} (hx : Little 24 x) :
    Does J (At Z) (code (e, x)) (still (Full.own (.bits e x))) bitsOf (bitsCode c) (2 ^ 38 + 300000) 0 :=
  (does_kept (.bits e x) nofun (tbl := fun w => w.snd.snd.snd.snd.fst) (put := putAt 4) (b := 70941) (m := 1) rfl (by
      have := size_label e; have := pair_size hx; change (code e).size + (code x).size + 1 ≤ _; omega) (fun _ => ⟨_, by decide, rfl⟩) (fun _ _ => ⟨_, by decide, rfl⟩)
    (fun s w p => p.2.2.2.2.1 (e, x)) (fun s w y u p a => ⟨p.1, p.2.1,
      fun e' => (congrArg (maybe _ · _) (update_of_ne (show Full.Own.seed e' ≠ .bits e x from nofun) ..)).mpr (p.2.2.1 e'),
      fun e' => (congrArg (maybe _ · _) (update_of_ne (show Full.Own.mask e'.1 e'.2 ≠ .bits e x from nofun) ..)).mpr (p.2.2.2.1 e'), fun e' => by
        change maybe _ _ (Val.get (Val.put _ _ _) _)
        rw [get_put]
        by_cases z : e' = (e, x)
        · subst z; rw [if_pos rfl]; simp only [update_self]; exact ⟨rfl, a⟩
        · rw [if_neg fun w => z (code_inj w)]
          exact (congrArg (maybe _ · _) (update_of_ne (a := Full.Own.bits e'.1 e'.2) (fun w => z (Prod.ext (Full.Own.bits.inj w).1 (Full.Own.bits.inj w).2)) ..)).mpr (p.2.2.2.2.1 e'), p.2.2.2.2.2⟩)
    (fun _ _ => rfl) fun s w p => (ex_val (hc _ _ J e x _ p.2.2.2.2.2.2 hx)).after (k := 25) rfl).le (by omega) le_rfl
/-- On ((a label, the weights at hand), the desk): a value through the points. -/
theorem ev_through {N : ℕ} (hk : k ≤ N) (hK : N ≤ 2048) {l : Party V.G} {x : Fin k → Fq} {u : Fin V.G.f → Fin k → Fq} {P : Fin V.G.f ↪ Party V.G} {c₁ c₂ c₃ c₄ n₁ n₂ n₃ n₄}
    (h₁ : Ev lib v (wts P) (table (weighed V.G.f)) c₁ n₁) (h₂ : Ev lib v l asCode c₂ n₂) (h₃ : Ev lib v x (nums k) c₃ n₃) (h₄ : Ev lib v u (table (nums k)) c₄ n₄) :
    Ev lib v (through P x u l) (nums k) (.comp (lin_made k N _ hk hK (few (V := V))).code (.pair (ap .get c₁ c₂) (.pair c₃ c₄))) (n₁ + n₂ + n₃ + n₄ + N * 116000 + 130) := by
  rw [through_wts]
  exact (((ev_get h₁ (sized_of_code h₂ (size_party l))).two (h₃.two h₄)).comp fun _ ⟨_, _, e₁, p₁, _, _, e₂, p₂, p₃⟩ => by
    subst e₁ e₂; exact (lin_made k N _ hk hK (few (V := V))).spec lib _ _ _ _ _ _ p₁ p₂ p₃).le (by omega)
abbrev wtsAt : Code := .comp .fst (.comp .snd (.comp .snd (.comp .snd (.comp .snd .snd))))
/-- On ((a label, the code of the seed, the code of the blocks and the opening), the desk). -/
abbrev showCode (c : Code) : Code := .comp (.pair (.num 0) (.pair (ap .put (.comp .fst (.comp .snd .fst)) (.pair .snd (.pair (.num 1) (.comp .snd (.comp .snd (.comp .fst .fst))))))
  (.comp (.pair (ap .put (.comp .fst (.comp .snd .snd)) (.pair (.comp .fst .fst) (.pair (.num 1) (.comp .snd .fst)))) (.comp .snd (.comp .snd .snd))) .fst)))
  (.pair .id (.comp c (.pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst)))))
theorem show_ex {e : Label V.G} {σ : Fin 17 → Fq} {x : Value} {s w i} (h : At (K := K) { Z with Φ := fun u => ∀ z ∈ u e, z.1 = σ } i s w) (hZ : ∀ u, Z.Φ u) :
    Ex lib 0 J (pair (code (e, σ, x)) w) (shows e (σ, x) s) (fun y z => At Z (i + 1) y.2 z.snd) (showCode K.c) 70000 := by
  have := K.small (e, σ); have := size_label e
  refine ex_pure (((evAfter (c' := .pair (.comp .fst .fst) (.comp .fst (.comp .snd .fst))) (k := 9) (K.ev (e, σ)) rfl).keep (m' := 4000) fun _ a => a ▸
    ⟨pair (num 0) (pair (w.fst.put (K.key (e, σ)).path (code (some x))) (pair (w.snd.fst.put (code e).path (code (some (σ, x)))) w.snd.snd)),
    1 + (5 + (1 + (2 + 7 + 1) + 1) + 1 + 2 * (K.key (e, σ)).size + 1 + (1 + (5 + (3 + (2 + 3 + 1) + 1) + 1 + 2 * (code e).size + 1 + 5 + 1) + 1) + 1) + 1, rfl,
    ⟨⟨cells_show h.1.1 e σ x h.2.2, Nilas.Core.table_put (x := e) h.1.2.1 rfl, h.1.2.2⟩, writes_le (grew h.2.1 (e, σ) x) (by omega), hZ _⟩, by omega⟩).le (by decide))
variable (K) in
theorem tail_made : Made 1900 fun d => ∀ k J (Z : Fixed K k), (∀ u, Z.Φ u) → ∀ (e : Label V.G) (l : Party V.G) (y : Pair × RangeKeys.Op) (σ : Fin 17 → Fq) (b : Blocks) u s i w w' t,
    table (nums 17) u t.fst → At (K := K) { Z with Φ := fun u => ∀ z ∈ u e, z.1 = σ } i s t.snd →
    Ex lib 0 J (pair (pair (pair (pair (code (e, l, y)) (code σ)) w) (pair (code b) w')) t) (((fun _ => through Z.P σ u l) <$> shows e (σ, b, y.2)) s)
      (fun y z => nums 17 y.1 z.fst ∧ At Z (i + 1) y.2 z.snd) d 2200000 := by
  apply Exists.intro
  refine ⟨fun k J Z hZ e l y σ b u s i w w' t p p' => ?_, ?_⟩
  · let x := pair (pair (pair (pair (code (e, l, y)) (code σ)) w) (pair (code b) w')) t
    have th := ev_through (v := x) (N := 17) le_rfl (by decide) (rd (.comp wtsAt (.comp .snd .snd)) 15 p'.1.2.2.2.2.2.1)
      (rd (x := l) (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl)
      (evAfter (c' := .comp .snd (.comp .fst (.comp .fst .fst))) (k := 7) ((loadNums 17 17 le_rfl (by decide)).spec lib σ) rfl) (rd (.comp .fst .snd) 3 p)
    have sh (a : Val) := (show_ex (J := J) (x := (b, y.2)) p' hZ).after (v := pair x a) (c' := .comp (.pair (.pair (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))
      (.pair (.comp .snd (.comp .fst (.comp .fst .fst))) (.pair (.comp .fst (.comp .snd .fst)) (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst)))))))))
      (.comp .snd .snd)) .fst) (k := 43) rfl
    exact (Ex.from ((ev_id (r := fun _ t => t = x) (x := ()) rfl).two th) fun _ ⟨_, a, e₁, e₂, e₃⟩ => by
      subst e₁ e₂
      exact Ex.mapBy (f := fun r : Unit × Both V.G (Y V k) => (through Z.P σ u l, r.2)) (r' := fun y z => nums 17 y.1 z.fst ∧ At Z (i + 1) y.2 z.snd) (c' := .pair (.comp .snd .fst) (.comp .snd .snd)) (m' := 7) (sh a) fun r =>
        ⟨pair a r.w.snd, 7, rfl, ⟨e₃, r.ok⟩, le_rfl⟩).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by decide +kernel)
omit [Roomy F] in
theorem share_run (P : Fin V.G.f ↪ Party V.G) (e l y σ) (s : Both V.G (Y V k)) : share P e l y σ s = still (Full.own (.bits e y.1)) s >>= fun b =>
    still (Full.own (.seed e)) b.2 >>= fun u => ((fun _ => through P σ u.1 l) <$> shows e (σ, b.1.1, y.2)) u.2 := rfl
variable (K) in
theorem rest_made (c : Code) : Made (c.size + 3000) fun d => ∀ k J (Z : Fixed K k), Backs Z c → (∀ u, Z.Φ u) → ∀ (e : Label V.G) (l : Party V.G) (y : Pair × RangeKeys.Op),
    Little 24 y.1 → ∀ (σ : Fin 17 → Fq) s w i, At (K := K) { Z with Φ := fun u => ∀ z ∈ u e, z.1 = σ } i s w →
    Ex lib 0 J (pair (pair (code (e, l, y)) (code σ)) w) (share Z.P e l y σ s) (fun y z => nums 17 y.1 z.fst ∧ At Z (i + 1) y.2 z.snd) d (2 ^ 38 + 2800000) := by
  have : Sized c c.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun k J Z hc hZ e l y hy σ s w i u => ?_, ?_⟩
  · let Z' : Fixed K k := { Z with Φ := fun u => ∀ z ∈ u e, z.1 = σ }
    let v := pair (code (e, l, y)) (code σ)
    have one := (does_bits (J := J) (Z := Z') hc e hy).up (v := v) (.pair (.comp .fst .fst) (.comp .fst (.comp .snd (.comp .snd .fst)))) (k := 11) rfl s w i u
    have two (b : Blocks) (s' t) (h : At Z' i s' t) : Ex lib 0 J (pair (pair v w) (pair (code b) t)) (still (Full.own (.seed e)) s' >>= fun u =>
        ((fun _ => through Z.P σ u.1 l) <$> shows e (σ, b, y.2)) u.2) (fun y z => nums 17 y.1 z.fst ∧ At Z (i + 1) y.2 z.snd) _ _ :=
      ex_then ((does_seed (J := J) (v := v) (kc := .comp .fst .fst) (m := 3) rfl _ _ _ h).after (c' := .pair (.comp .fst .fst) (.comp .snd .snd)) (k := 7) rfl) fun u =>
        (tail_made K).spec k J Z hZ e l y σ b _ _ _ w t u.w u.ok.1 u.ok.2
    rw [share_run]
    exact (ex_then one fun b => (two b.a.1.1 _ _ b.ok.2).after (c' := .pair .fst (.pair (.comp .fst .snd) (.comp .snd .snd))) (k := 9)
      (by rw [← show b.w.fst = code (α := Blocks) b.a.1.1 from b.ok.1]; rfl)).mono (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log]; omega)
variable (K) in
/-- On the code of (a label, a party, a vector, an opening). -/
theorem share_made (c : Code) : Made (c.size + 3600) fun d => ∀ k J (Z : Fixed K k), Backs Z c → (∀ u, Z.Φ u) → ∀ (e : Label V.G) (l : Party V.G) (y : Pair × RangeKeys.Op),
    Little 24 y.1 → Does J (At Z) (code (e, l, y)) (lift (Full.seedShare Z.P e l y)) (nums 17) d (2 ^ 38 + 2 ^ 22) 1 := by
  have : Sized c c.size := ⟨le_rfl⟩
  apply Exists.intro
  refine ⟨fun k J Z hc hZ e l y hy s w i u => ?_, ?_⟩
  · rw [lift_seedShare]
    let v := code (e, l, y)
    have look : Ev lib (pair v w) (s.1 e) (maybe asCode) _ _ := Nilas.Core.code_maybe (ev_get (rd (.comp .fst (.comp .snd .snd)) 5 u.1.2.1)
      (rd (r := sized 537) (.comp .fst .fst) 3 ⟨rfl, size_label e⟩))
    have first : Ex lib 0 J (pair v w) ((s.1 e).elim (sample (unif RangeKeys.Op)) fun z => pure z.1) (fun σ t => t = code σ ∧ ∀ z ∈ s.1 e, z.1 = σ) _ _ :=
      ex_opt (fun o : Option (RangeKeys.Op × (Y V k).Bits × RangeKeys.Op) => o.elim (sample (unif RangeKeys.Op)) fun z => pure z.1) look
        (fun h => (((line_made 17 le_rfl).spec _ _ J _).recode fun z => (storeNums 17 17 le_rfl (by decide)).spec lib _ _ z.ok).mono
          (fun _ _ p => ⟨p, by rw [h]; nofun⟩) le_rfl)
        fun z h => ex_pure (rd (.comp .fst .snd) 3 ⟨congrArg Val.fst z.ok, by rw [h]; rintro _ ⟨⟩; rfl⟩)
    have rest (σ : Fin 17 → Fq) (hσ : ∀ z ∈ s.1 e, z.1 = σ) := (rest_made K c).spec k J Z hc hZ e l y hy σ s w i ⟨u.1, u.2.1, hσ⟩
    exact (ex_then first fun σ => (rest σ.a σ.ok.2).after (c' := .pair (.pair (.comp .fst .fst) .snd) (.comp .snd .fst)) (k := 9) (by rw [σ.ok.1]; rfl)).mono
      (fun _ _ => id) (by omega)
  · exact Sized.out.trans (by norm_num [size_log])
end Cost.Range.Seeds
