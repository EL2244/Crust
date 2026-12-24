import Cost.Proof.Nilas.Commit
/-! # Nilas on the machine: Finish and Answer -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Nilas
open Classical Common _root_.Nilas Val Cost.Mldsa Cost.Ladder Finset Function
open Cost.Short (pairOf)
open Data (code)
open Cost.Short (ev_up ev_sf ev_ff ev_both ev_at ev_fst)
open ShortLived (dec steered charge worst)
variable {Q Q' α β X : Type} {R : Q → Type} {R' : Q' → Type} {J : Port Q' R'} {E : Library} {v w : Val} {c c' : Code} {b k m m' n g L : ℕ}

/-! ## Strings -/
/-- Places as bytes. -/
theorem places_made : Made 200 fun c => ∀ E k b (S : List ℕ) w, many (sized b) k S w →
    Ev E w (S.map (Fin.ofNat 256)) (sized (8 * k + 2)) c (k * (400 + 10 * b + 90 * k) + 100) := by
  apply Exists.intro
  refine ⟨fun E k b S w p => ?_, ?_⟩
  · exact ((ev_id p).walk (x := ([] : Bytes)) (fun d => sized (8 * d.length + 2) (d.map (Fin.ofNat 256))) inferInstance (fun _ => id)
      (m'' := 300 + 10 * b + 89 * k) (fun d y t e u s q q' => by
        have := done_lt e p.1
        have h1 : Ev E (pair (pair w s) u) (d.map (Fin.ofNat 256)) (sized (8 * k + 2)) _ _ := Ev.soFar (sized_le (by omega) q')
        have h2 : Ev E (pair (pair w s) u) y (sized b) _ _ := ev_snd q
        have h3 : Ev E (pair (pair w s) u) (Fin.ofNat 256 y :: []) (sized _) _ _ := Ev.wantCode
        refine ((inferInstance : Ev E (pair (pair w s) u) (d.map (Fin.ofNat 256) ++ [Fin.ofNat 256 y]) (sized _) _ _).as (e' := ())
          (r' := fun _ => sized (8 * (d ++ [y]).length + 2) ((d ++ [y]).map (Fin.ofNat 256))) fun _ z => sized_pack.2 ⟨by rw [z.1, List.map_append]; rfl, by simp⟩).le ?_
        have := wd_le (8 * k + 2); generalize wd (8 * k + 2) = x at *; norm_num [wd_eq, size_log]; omega)
      fun _ q => sized_le (by have := p.1; omega) q).le (by
      have := Nat.mul_le_mul_left k (show 300 + 10 * b + 89 * k + k.size + 23 ≤ 400 + 10 * b + 90 * k by
        have := Nat.size_le.2 k.lt_two_pow_self; omega)
      omega)
  · exact Sized.out.trans (by decide +kernel)
theorem terms_made : Made 600 fun c => ∀ E (τ : Terms) w, trm τ w → Ev E w τ.bytes (sized 2200) c 40000 :=
  ⟨_, fun E τ w p => by
    have : Has _ τ w := ⟨p⟩
    have h1 := wide 8 (inferInstance : Ev E w τ.notBefore _ _ _)
    have h2 := wide 8 (inferInstance : Ev E w τ.notAfter _ _ _)
    have h3 := wide 1 (Ev.wantCode : Ev E w τ.free.length _ _ _)
    exact (Ev.wantCode : Ev E w (Mldsa.le 8 τ.notBefore ++ Mldsa.le 8 τ.notAfter ++ Mldsa.le 1 τ.free.length ++ τ.free) _ _ _).mono
      (fun _ => sized_le (by decide)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
/-- What a party signs, from the digest of the committee, the opened key and the public key. -/
theorem vouch_made : Made 6000 fun c => ∀ E (h : Dig) (o : Opened) pk w, both (sized 514) (both opn pkey) (h, o, pk) w →
    Ev E w (formatted vouchContext (Vouch.mk h o.S pk o.terms).bytes) (sized 20000) c 9000000 := by
  have l : vouchContext.length ≤ 12 := by decide +kernel
  have : Sized (word vouchContext) 98 := ⟨Sized.out.trans (by omega)⟩
  apply Exists.intro
  refine ⟨fun E h o pk w p => ?_, ?_⟩
  · have : Var w h _ .fst 1 := ⟨fun _ => ⟨_, _, rfl, p.1, le_rfl⟩⟩
    have : Var w o _ (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p.2.1, le_rfl⟩⟩
    have : Var w pk _ (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p.2.2, le_rfl⟩⟩
    have s : Ev E w o.S _ _ _ := inferInstance
    have h1 := wide 1 ((inferInstance : Ev E w o.S.length (upto 128) _ _).as fun _ => upto_sized)
    have h2 := s.comp (places_made.spec E _ _ _)
    have h3 := (inferInstance : Ev E w o.terms _ _ _).comp (terms_made.spec E _)
    have h4 : Ev E w (List.ofFn h ++ Mldsa.le 1 o.S.length ++ o.S.map (Fin.ofNat 256) ++ pk.encode ++ o.terms.bytes) (sized _) _ _ := Ev.wantCode
    exact ((ev_word (k := 12) _ l).via h4 (format_made.spec E _ _ _ _)).mono (fun _ => sized_le (by decide)) (by decide +kernel)
  · exact Sized.out.trans (by decide +kernel)

/-! ## Openings -/
theorem via_mapM {f : (x : Q) → Prog Q' R' (R x)} (h : α → Prog Q R β) : ∀ l : List α, (l.mapM h).via f = l.mapM fun x => (h x).via f
  | [] => rfl
  | x :: l => by simp only [List.mapM_cons, Common.via_bind, via_mapM h l]; rfl
theorem firsts_made : Made 200 fun c => ∀ (X : Type) [Data X] E (l : List (Dig × X)) (ds : List Dig) u w, many asCode 128 l u →
    many (sized 514) 128 ds w → Ev E (pair u w) (l.map (·.1) = ds) (sized 2) c 150000 :=
  ⟨_, fun X _ E l ds u w p p' => by
    have h1 := (ev_fst (E := E) (b := w) p).revMap (f := (·.1)) fun z => sized_of_code (code_fst (ev_snd z.ok)) (dig_size _)
    have h2 : Ev E (pair u w) (l.map (·.1)) (many (sized 514) 128) _ _ :=
      (inferInstance : Ev E _ (l.map (·.1)).reverse.reverse _ _ _).as fun _ z => by simpa using z
    have h2 := h2.coded
    have h3 := (ev_snd (E := E) (v := u) p').coded
    exact (Ev.want (r := sized 2)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem seconds_made : Made 200 fun c => ∀ (X : Type) [Data X] E (l : List (Dig × X)) u, many asCode 128 l u →
    Ev E u (l.map (·.2)) (many asCode 128) c 15000 :=
  ⟨_, fun X _ E l u p => by
    have h1 := (ev_id (E := E) p).revMap (f := (·.2)) fun z => code_snd (ev_snd z.ok)
    exact ((inferInstance : Ev E _ (l.map (·.2)).reverse.reverse _ _ _).as fun _ z => by simpa using z).le (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
/-- The values at the openings. On (digest, (places, openings)); `t` is the tag of the points. -/
theorem got_made (t : ℕ) (ht : t < 8) : Made 300 fun c => ∀ L b hb g (X : Type) [Data X] (x : ℕ × Seed → _root_.Nilas.Code (stock L).PK b (Dig × X))
    (d : Dig) (S : List ℕ) (ops : List Seed) w, both (sized 514) (both (many (sized 9) 128) (many (sized 386) 128)) (d, S, ops) w →
    (∀ y v c m, Ev lib v (d, y.1, y.2) (sized 911) c m → Ex lib 0 (points L hb g).port v ((x y).via onO) asCode
      (.comp .ask (.pair (.num 1) (.pair (.num t) c))) (m + 911 + toll g (2 ^ 11) + 20)) →
    Ex lib 0 (points L hb g).port w (((S.zip ops).mapM x).via onO) (many asCode 128) c (300000 + 128 * toll g (2 ^ 11)) := by
  have : Sized (.num t) 4 := ⟨Nat.succ_le_succ (Nat.size_le.2 ht)⟩
  apply Exists.intro
  refine ⟨fun L b hb g X _ x d S ops w p h => ?_, ?_⟩
  · have h1 : Ev lib w S _ (.comp .fst .snd) 3 := ⟨_, _, rfl, p.2.1, le_rfl⟩
    have h2 : Ev lib w ops _ (.comp .snd .snd) 3 := ⟨_, _, rfl, p.2.2, le_rfl⟩
    erw [via_mapM]
    refine (Ex.mapM (f := fun y => (x y).via onO) (r' := asCode) (s := fun _ => asCode) (e := ⟨rfl⟩) (s' := fun _ => many asCode 128) (e' := ⟨rfl⟩) (h := (inferInstance : Ev lib w (S.zip ops) _ _ _)) (h' := fun z =>
      h z.a _ _ _ (sized_of_code (code_pair
        (⟨w.fst, 3, rfl, p.1.1, le_rfl⟩ : Ev lib (pair w z.w) d asCode (.comp .fst .fst) 3)
        (code_pair (⟨z.w.fst, 3, rfl, z.ok.1.1, le_rfl⟩ : Ev lib (pair w z.w) z.a.1 asCode (.comp .fst .snd) 3)
          (⟨z.w.snd, 3, rfl, z.ok.2.1, le_rfl⟩ : Ev lib (pair w z.w) z.a.2 asCode (.comp .snd .snd) 3))) (by
          have := dig_size d; have := z.ok.1.1 ▸ z.ok.1.2; have := z.ok.2.1 ▸ z.ok.2.2
          change (code d).size + ((code z.a.1).size + (code z.a.2).size + 1) + 1 ≤ _; omega))) (h'' := fun z => Ev.want)).mono (fun _ _ => id) ?_
    generalize toll g (2 ^ 11) = a
    norm_num [size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem seeds {l : List Seed} (h : Ev E v l asCode c m) (e : l.length ≤ 128) : Ev E v l (many (sized 386) 128) c m :=
  as_bound h e fun x _ => Small.out (α := Seed) x
theorem turns_of {t : Fin 128 → ZMod 512} (h : Ev E v t (sized k) c m) : Ev E v t (table (sized (wd 512))) (.comp loadTurns.code c) (m + 10000 + 1) :=
  h.comp fun _ e => e.1 ▸ loadTurns.spec E t
variable (P : Params) [Ok P]

/-! ## Finish -/
def finishing (a : Rho × Mat) (ops : List Seed) (r : Party P L) (o : Opened) : _root_.Nilas.Code (stock L).PK P.b (Result (stock L).PK P.b Bytes) :=
  if ops.length ≠ P.T then pure (.error .malformed, r)
  else ((o.S.zip ops).mapM fun x => G (.share r.h x.1 x.2)) >>= fun got => if got.map (·.1) ≠ o.ds then pure (.error .opening, r) else
    pure (.ok (formatted vouchContext (Vouch.mk r.h o.S (PK.of a (o.sum - turned o.r (got.map (·.2)))) o.terms).bytes),
      { r with key := some (o.sum - turned o.r (got.map (·.2))) })
omit [Ok P] in
theorem finish_eq (a ops) (r : Party P L) : _root_.Nilas.finish P a ops r = r.opened.elim (pure (.error .state, r)) fun o =>
    r.key.elim (finishing P a ops r o) fun _ => pure (.error .state, r) := by
  unfold _root_.Nilas.finish; split
  next o h1 h2 => conv_rhs => rw [h1, h2]
                  rfl
  next h => cases h1 : r.opened <;> cases h2 : r.key <;> first | rfl | exact (h _ h1 h2).elim
/-- On (the code of the openings, (world, run)). -/
theorem finish_made : Made 12000 fun c => ∀ L g a (r : Party P L) ops u w, world a u → party r w →
    Ex lib 0 (points L (Ok.b (P := P)).2 g).port (pair (code ops) (pair u w)) ((_root_.Nilas.finish P a ops r).via onO) (both (sized (2 ^ 15)) party) c
      (stepFee g (code ops).size) := by
  apply Exists.intro
  refine ⟨fun L g a r ops u w q p => ?_, ?_⟩
  · have hT := Ok.T (P := P)
    let v := pair (code ops) (pair u w)
    have R : Var v r party (.comp .snd .snd) 3 := ⟨fun _ => ⟨_, _, rfl, p, le_rfl⟩⟩
    have aO : Var v ops asCode .fst 1 := ⟨fun _ => ⟨_, _, rfl, rfl, le_rfl⟩⟩
    have aW : Var v a world (.comp .fst .snd) 3 := ⟨fun _ => ⟨_, _, rfl, q, le_rfl⟩⟩
    rw [finish_eq]
    refine Ex.mono (via_opt (inferInstance : Ev lib v r.opened _ _ _) (fun _ => via_pure (refuse inferInstance Ev.want)) fun o ho =>
      via_opt (x := finishing P a ops r o.a) (k := fun _ => pure (.error .state, r)) (inferInstance : Ev lib _ r.key _ _ _) (fun _ => by
        have R' : Ev lib (pair v o.w) r party _ _ := Ev.want
        have D : Ev lib (pair v o.w) ops asCode _ _ := Ev.want
        have s1 := ev_length (as_many D) (ev_T P) hT
        unfold finishing
        exact via_if (Ev.want (e := ¬ ops.length = P.T) (r := sized 2)) (fun _ => via_pure (refuse inferInstance R')) fun h1 =>
          via_then (Ex.from (ev_both (inferInstance : Ev lib _ r.h _ _ _) (ev_both (inferInstance : Ev lib _ o.a.S _ _ _)
            (seeds D ((not_not.1 h1).le.trans hT)))) fun z z' => (got_made 2 (by decide)).spec L _ _ g _ _ _ _ _ z z' fun y _ _ _ h =>
              ex_G (x := .share r.h y.1 y.2) (k := 2 ^ 11) 2 h (by decide)) fun got => by
          let v' := pair (pair v o.w) got.w
          have R'' : Ev lib v' r party _ _ := Ev.want
          have s2 := (ev_snd (E := lib) (v := pair v o.w) got.ok).via (inferInstance : Ev lib v' o.a.ds _ _ _) (firsts_made.spec _ lib _ _)
          have s3 := (turns_of (inferInstance : Ev lib v' o.a.r _ _ _)).via ((ev_snd got.ok).comp (seconds_made.spec _ lib _))
            ((turnedMod Common.q wd_q).spec lib _ _)
          have s4 := six_of (code_of_sized (inferInstance : Ev lib v' o.a.sum _ _ _))
          have s5 : Ev lib v' (o.a.sum - turned o.a.r (got.a.map (·.2))) (vec 6) _ _ := inferInstance
          exact via_if (Ev.want (e := ¬ got.a.map (·.1) = o.a.ds) (r := sized 2)) (fun _ => via_pure (refuse inferInstance R'')) fun _ =>
            via_pure (s5.store.keep fun t ht => by
              have R₃ : Ev lib (pair v' t) r party _ _ := Ev.want
              have k : Ev lib (pair v' t) (o.a.sum - turned o.a.r (got.a.map (·.2))) asCode _ _ := ev_snd ht
              exact accept ((ev_both (inferInstance : Ev lib _ r.h _ _ _) (ev_both (Ev.want (e := o.a)) ((Ev.want (e := a) (r := world)).via k
                fun y z y' z' => z' ▸ pk_made.spec lib a _ y y'))).comp (vouch_made.spec lib _ _ _)) (ev_set R₃ (code_op R₃) (code_opened R₃)
                (code_some k) (code_made R₃) (code_count R₃) (code_answered R₃) (code_ledger R₃) (code_spent R₃) (code_nonces R₃) { p.2.2 with })))
        fun _ _ => via_pure (refuse inferInstance Ev.want)) (fun _ _ => id) ?_
    unfold stepFee
    generalize toll g (2 ^ 11) = a; generalize toll g ((code ops).size + 2 ^ 19) = a'
    norm_num [wd_eq, size_log]; omega
  · exact Sized.out.trans (by decide +kernel)
end Cost.Nilas
