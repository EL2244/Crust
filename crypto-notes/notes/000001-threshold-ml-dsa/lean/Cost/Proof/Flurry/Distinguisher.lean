import Cost.Proof.Flurry.Outer
/-! # Flurry on the machine: the distinguisher for the KEM -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Honest
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Circuit Shape
open Cost.Range (rd ev_get ev_same signCode signFee eufAns bare onH onH_hash)
open Cost.Nilas (ex_then code_pair same_via)
open Cost.Nilas.Core (ev_put ev_eq)
variable {F : Form} {Q α β : Type} {R : Q → Type}

/-- A string that is not small is dropped. -/
def clamp (y : Bytes) : Bytes := if Small y then y else []
theorem clamp_small (y : Bytes) : Small (clamp y) := by unfold clamp; split_ifs with h; exacts [h, (bytes_size _).le.trans (by decide)]
abbrev clampCode (c : Code) : Code := .ite (.ite (ap .sub (ap .bits c (.num 0)) (.num 32767)) (.num 0) (.num 1)) c (.num 1)
theorem ev_clamp {v c m} {y : Bytes} (h : Ev lib v y (sized (2 ^ 18)) c m) : Ev lib v (clamp y) (fun y u => u = code y ∧ Small y) (clampCode c) (2 * m + 2 ^ 18 + 100) :=
  (Ev.branch (p := Small y) ((Range.ev_le (Ev.bits (x := (code y).nat) ⟨h.out⟩) (ev_num 32767 16)).test Nat.lt_succ_iff.symm) (fun _ => test_zero)
    (fun e => h.as fun _ u => by rw [clamp, if_pos e]; exact ⟨u.1, e⟩) fun e => rd (.num 1) 2 (by
      rw [clamp, if_neg e]; exact ⟨rfl, (bytes_size _).le.trans (by decide)⟩)).le (by rw [show wd (2 ^ 18) = 20 by decide +kernel]; omega)
def fitted (ch : Challenge) : Challenge := (clamp ch.1, clamp ch.2.1, ch.2.2)
def kept : Rep (Held' F) := fun k r => ring k.1 r.fst ∧ r.snd.fst = code k.2.1 ∧ Small k.2.1.2.1 ∧ table (table asCode) k.2.2 r.snd.snd
theorem same_beyond [Fine F] {p p' : Prog _ (Beyond F.G PairKey) α} (h : Cost.Close (2 ^ 17) 0 p p') : Ladder.Same p p' := fun σ g s => by
  have fits : ∀ x (r : Beyond F.G PairKey x), (code r).size ≤ 2 ^ 17
    | .inl (.inl _), r => (out_size r).le.trans (by decide) | .inl (.inr z), r => answer_size z r | .inr _, r => (Cost.Small.out (α := Option PairKey) r).trans (by decide)
  have one (φ : α × σ → ENNReal) (hφ : ∀ a, φ a ≤ 1) : avg (lawWith g p s) φ = avg (lawWith g p' s) φ :=
    le_antisymm (by simpa using h σ g s (fun x _ r _ => fits x r.1) φ hφ) (by simpa using h.symm σ g s (fun x _ r _ => fits x r.1) φ hφ)
  ext y
  have := one (fun r => if r = y then 1 else 0) fun r => by split_ifs <;> simp
  simpa [avg] using this
/-- Only the values that the code gives matter. -/
theorem same_on [Data α] [Nonempty α] [Faithful α] {γ v c n} {p : P α} {T : α → Prop} (h : Ex lib 0 (bare γ).port v (p.via (bare γ).hash) (fun y w => w = code y ∧ T y) c n)
    (a₀ : α) (h₀ : T a₀) (look : Bytes → Prog Q R Out) {f f' : α → Prog Q R β} (e : ∀ a, T a → Ladder.Same (f a) (f' a)) : Ladder.Same (p.via look >>= f) (p.via look >>= f') := by
  let k (a : α) : α := if T a then a else a₀
  have one (g : α → α) (hg : ∀ a, T a → g a = a) := same_of_sim h.out (fun y => g (decode y.1)) fun a y _ x => by rw [x.1.1, decode_code, hg a x.1.2]
  have two : Ladder.Same (k <$> p.via (bare γ).hash) (p.via (bare γ).hash) :=
    ((Ladder.Same.left (one id fun _ _ => rfl).symm _).trans (.of_eq (Cost.bind_bind ..))).trans (one k fun _ h => if_pos h)
  have three : Ladder.Same (k <$> p.via look) (p.via look) := by
    have : Ladder.Same (onH look (k <$> p.via (bare γ).hash)) (onH look (p.via (bare γ).hash)) := same_via two _
    rwa [show onH look (k <$> p.via (bare γ).hash) = k <$> onH look (p.via (bare γ).hash) from Common.via_map .., onH_hash] at this
  refine (three.symm.left f).trans (.trans ?_ (three.left f'))
  rw [bind_map_left, bind_map_left]
  exact .right _ fun a => e _ (by simp only [k]; split_ifs with x; exacts [x, h₀])
theorem cca_fitted [Fine F] {γ t} (kit : KitCode F) (ht : F.kit.Within γ t) {D D' : Challenge → Prog _ (Beyond F.G PairKey) Prop}
    (h : ∀ e c s, Small e → Small c → Ladder.Same (D (e, c, s)) (D' (e, c, s))) : (F.kit.among F.G).cca (realm F.G).env D = (F.kit.among F.G).cca (realm F.G).env D' := by
  have z : Small [] := (bytes_size _).le.trans (by decide)
  refine congrArg₂ (· - ·) ?_ ?_ <;>
  exact Ladder.Same.pr (same_on (kit γ t ht).1 ([], []) ⟨z, z⟩ _ fun y hy => same_on ((kit γ t ht).2.1 y.1 hy.1) ([], 0) z _ fun c hc => .right _ fun u => same_via (h _ _ _ hy.1 hc) _) _
variable [hF : Fine F]
theorem before_made (y : Party F.G × Party F.G) : Made 1200 fun c => ∀ (i j : Party F.G), Ev lib (code (i, j)) ((i, j) ∈ pairs F.G ∧ toLex (i, j) < toLex y) (sized 2) c 22000 := by
  have a := Honest.party_size y.1; have b := Honest.party_size y.2
  have : Sized (.num y.1.val) 8 := ⟨a⟩; have : Sized (.num y.2.val) 8 := ⟨b⟩
  apply Exists.intro
  refine ⟨fun i j => ?_, ?_⟩
  · have I : Ev lib (code (i, j)) i (sized 8) .fst 1 := rd _ 1 ⟨rfl, Honest.party_size i⟩
    have K : Ev lib (code (i, j)) j (sized 8) .snd 1 := rd _ 1 ⟨rfl, Honest.party_size j⟩
    have c₁ := ev_flag ((fixedSet_made F.N few F.C).spec lib _) I; have c₂ := ev_flag ((fixedSet_made F.N few F.C).spec lib _) K
    have n₁ : Ev lib (code (i, j)) (¬ i ∈ F.C) (sized 2) _ _ := inferInstance
    have n₂ : Ev lib (code (i, j)) (¬ j ∈ F.C) (sized 2) _ _ := inferInstance
    have I' : Ev lib (code (i, j)) i.val (sized 8) .fst 1 := ⟨I.out⟩
    have K' : Ev lib (code (i, j)) j.val (sized 8) .snd 1 := ⟨K.out⟩
    have Y : Ev lib (code (i, j)) y.1.val (sized 8) _ 8 := ev_num _ 8 a
    have Y' : Ev lib (code (i, j)) y.2.val (sized 8) _ 8 := ev_num _ 8 b
    have l₁ := Range.ev_le (ev_succ I') K'; have l₂ := Range.ev_le (ev_succ I') Y
    have l₃ := ev_and (ev_eq I' Y) (Range.ev_le (ev_succ K') Y')
    have l₄ : Ev lib (code (i, j)) (i.val + 1 ≤ y.1.val ∨ i.val = y.1.val ∧ j.val + 1 ≤ y.2.val) (sized 2) _ _ := inferInstance
    exact ((ev_and (ev_and l₁ (ev_and n₁ n₂)) l₄).test (by simp only [pairs, mem_filter_univ, Prod.Lex.toLex_lt_toLex, Fin.ext_iff]; rfl)).le (by decide)
  · exact Sized.out.trans (by decide +kernel)
theorem kemProgram (hS : StepCode F (fun _ => True) (2 ^ 18)) (hC : CertifiedCode F) (hK : ChecksCode F) (kit : KitCode F) (hR : RealCode F true) (hD : FrontCode F true) :
    KemProgram F := fun y => by
  let draw := (ring_made kit tagged).code
  have : Sized draw (F.kit.gen.size + 9415) := ⟨Sized.out⟩
  have s₁ := Honest.party_size y.1; have s₂ := Honest.party_size y.2
  have : Sized (.num y.1.val) 8 := ⟨s₁⟩; have : Sized (.num y.2.val) 8 := ⟨s₂⟩
  have z₀ : (code (0 : PairKey)).size ≤ 258 := key_size _
  have : Sized (quote (code (0 : PairKey))) 258 := ⟨(size_quote _).trans_le z₀⟩
  let k : Code := .comp .snd (.comp .fst .fst); let ch : Code := .comp .fst (.comp .fst .fst)
  let pre : Code := .comp (.comp (.comp (seat .snd (vkCode F k) (ap .put (ekCode F k) (.pair (.num y.2.val) (clampCode (.comp .fst ch))))
    (upToBy (.num F.N) (.num 0) (ap .put .snd (.pair (.comp .snd .fst) (.comp (ap .get (ap .get (.comp (.comp .snd .fst) .fst) .snd) .snd) .fst)))) (blank_made F).code
    (.pair k (.pair (.pair (clampCode (.comp .fst ch)) (.pair (clampCode (.comp (nth 1) ch)) (.comp (.comp .snd .snd) ch))) (.comp .snd .fst))))
    (.pair .id seedA_made.code)) (.pair .id (square_made F).code)) (.pair .id draw)
  let use := useCode F (signCode F.L hF.out.2.2.2.2).code (.comp .fst ringCode) (lookBy tagged)
  have su : use.size ≤ _ := use_size (.comp .fst ringCode) tagged (by decide) (by decide)
  have : Sized use use.size := ⟨le_rfl⟩
  let tag (j : ℕ) (p : Party F.G) : Code := ap .eq (.pair (.comp .fst .fst) (.comp (nth 1) .fst)) (.pair (.num j) (.num p.val))
  let ij : Code := .pair (.comp (nth 1) (.comp .fst .fst)) (.comp (nth 2) (.comp .fst .fst))
  let post : Code := .ite (.ite (ap .eq (.comp .fst (.comp .fst .fst)) (.num 1)) (.comp (before_made y).code ij) (.num 0))
    (.pair (.comp .fst .snd) (ap .get (ap .get (.comp (.comp .snd .snd) (.comp ringCode (.comp .snd .fst))) (.comp (nth 1) (.comp .fst .fst))) (.comp (nth 2) (.comp .fst .fst)))) .snd
  obtain ⟨M, z, e, h⟩ := playing (κ := Held' F) (R := Beyond F.G PairKey) (I' := Challenge) (α' := Prop) true true hS hR hD hC hK (ask := tagged) (ans := eufAns) (a := pre) (b := beyond_made.code)
    (use := .ite (.ite (tag 1 y.1) (ap .eq (.comp (nth 2) .fst) (.num y.2.val)) (.num 0)) (.comp (.comp .snd (.comp .fst .snd)) (.comp ringCode .snd))
      (.ite (tag 2 y.2) (.comp (.ite .snd (.comp .snd .snd) (quote (code (0 : PairKey)))) (.pair .id (.comp .ask (.pair (.num 1) (.comp .snd (.comp .snd .fst)))))) (.comp post (.pair .id use))))
    (by decide) (Sized.out.trans (by decide)) (Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, show Nat.size 32767 = 15 by decide +kernel]; omega))
    (Sized.out.trans (by simp only [Nat.size_zero, Nat.size_one, sizes]; omega)) (Sized.out.trans (by decide))
  refine ⟨M, z, fun g t w x A ht hA => ?_⟩
  have C (ζ : ℕ → ℕ) (hζ : Monotone ζ) := h g (beside g ζ) t w x A 0 (ζ (2 ^ 16)) (raised PairKey) kept (kemUse y) beyond (fun c => kemPre y (fitted c))
    (fun s => Quickly F (Beyond F.G PairKey) g (library g (beside g ζ)) M s ∧ Passes g (library g (beside g ζ)) M (known (num 0)) (List.range 7) (node (known (num 0))) s) hA asking_beyond
    (fun s q => ⟨q, passes_beyond e _ s⟩) query_beyond
    (fun c l => (ex_then ((ring_made kit tagged).spec _ _ _ _ g t _ asking_beyond ht) fun r =>
      ex_then ((square_made F).spec _ _ _ _) fun u => Ex.mapBy (seedA_made.spec _ _ _ _) fun a => by
        let v := pair (pair (pair (code c) r.w) u.w) a.w
        change (code c.1).size + ((code c.2.1).size + (code c.2.2).size + 1) + 1 ≤ _ at l
        have K : Ev lib v r.a ring k 5 := rd k 5 r.ok
        have c₁ := ev_clamp (rd (E := lib) (v := v) (x := c.1) (.comp .fst ch) 7 ⟨rfl, by change (code c.1).size ≤ _; omega⟩)
        have c₂ := ev_clamp (rd (E := lib) (v := v) (x := c.2.1) (.comp (nth 1) ch) 9 ⟨rfl, by change (code c.2.1).size ≤ _; omega⟩)
        have U : Ev lib v u.a (table (table asCode)) (.comp .snd .fst) 3 := Short.ev_sf u.ok
        exact (ev_seat (κ := Held' F) (e := ⟨a.a, r.a.vk, update r.a.ek y.2 (fitted c).1, fun j => u.a j j, 0, r.a, fitted c, u.a⟩) (ev_snd a.ok) (ev_vk K)
          (ev_put (ev_ek K) (⟨_, _, rfl, ⟨rfl, s₂⟩, s₂⟩ : Ev lib v y.2 (sized 8) (.num y.2.val) 8) c₁)
          (evTable (N := 128) (hn := Range.up_num few) (s := fun _ => asCode) (f := fun j => u.a j j) (h := fun j => ev_get (ev_get (Short.ev_up U) (held_party few j)) (held_party few j)))
          ((blank_made F).spec _) (V := kept) ((K.two ((c₁.two (c₂.two (rd (r := asCode) (x := c.2.2) (.comp (.comp .snd .snd) ch) 9 rfl))).two U)).as
            fun _ ⟨_, _, e₁, a₁, _, _, e₂, ⟨_, _, e₃, a₂, _, _, e₄, a₃, a₄⟩, a₅⟩ => by
              subst e₁ e₂ e₃ e₄ a₄; exact ⟨a₁, by rw [a₂.1, a₃.1]; rfl, a₃.2, a₅⟩)).le (n := 2 ^ 24) (by decide +kernel)).mono (fun _ _ => id) (by omega))
    (fun r z hk => by
      have u := uses_ring kit (asking_beyond (β := PairKey) (ζ := ζ)) ht (rc := .comp .fst ringCode) (W := x.W) (z := z) rfl (by decide) hk.1
      have rq : request g = toll g (2 ^ 16) + 2 ^ 16 := rfl
      have no {j : ℕ} (hj : j < 4) (e : j ≠ 1) (i : Party F.G) (a : Val) : Ev lib (pair (pair (num j) (pair (code i) a)) z) False (sized 2)
          (.ite (tag 1 y.1) (ap .eq (.comp (nth 2) .fst) (.num y.2.val)) (.num 0)) 62 :=
        (Ev.branch (m' := 1) (ev_tagged hj (by decide) i y.1 a z) (fun _ => test_zero) (fun u => absurd u.1 e) fun _ => ev_false id).le (by decide)
      have pass {γ : Type} {j : ℕ} (hj : j < 4) (e : j ≠ 1) (a : Val) {p : Prog _ (Beyond F.G PairKey) γ} {T : Rep γ} {n} (u : Ex lib 0 (wire (Beyond F.G PairKey) g (beside g ζ)) (pair (pair (num j) a) z) p T use n) :
          Ex lib 0 (wire (Beyond F.G PairKey) g (beside g ζ)) (pair (pair (num j) a) z) p T (.comp post (.pair .id use)) (n + 30) := by
        have sj : j.size ≤ 2 := Nat.size_le.2 hj
        have := Ex.mapBy (f := id) u fun b => Ev.branch (p := False) (t := False) (rt := sized 2) (m := 20) (m' := 1) (c' := .pair (.comp .fst .snd)
            (ap .get (ap .get (.comp (.comp .snd .snd) (.comp ringCode (.comp .snd .fst))) (.comp (nth 1) (.comp .fst .fst))) (.comp (nth 2) (.comp .fst .fst))))
          ((Ev.branch (m' := 1) (c' := .comp (before_made y).code ij) (ev_eq (rd (r := sized 3) (x := j) (.comp .fst (.comp .fst .fst)) 5 ⟨rfl, Nat.succ_le_succ sj⟩) (ev_num 1 2)) (fun _ => test_zero)
            (fun u => absurd u e) fun _ => ev_false id).le (by decide)) (fun _ => test_zero) False.elim fun _ => ev_snd b.ok
        rw [id_map] at this; exact this.mono (fun _ _ => id) (by omega)
      refine ⟨fun i m l => (ex_test (n := 0) (no (j := 0) (by decide) (by decide) i _) False.elim fun _ => ex_test (n := 0) (ev_tagged (k := 0) (by decide) (by decide) i y.2 _ z)
          (fun e => absurd e.1 (by decide)) fun _ => pass (by decide) (by decide) _ (u.1 i m l)).mono (fun _ _ => id) (by omega), fun nm i j c l => ?_,
        fun nm i j c l => (ex_test (n := 0) (no (j := 2) (by decide) (by decide) j _) False.elim fun _ => ex_test (n := request g + ζ (2 ^ 16) - 200) (ev_tagged (k := 2) (by decide) (by decide) j y.2 _ z)
          (fun e => ?_) fun e => by
            rw [show kemUse y r (.decaps nm i j c) = ringed (raised PairKey) r.1 (.decaps nm i j c) from if_neg fun x => e ⟨rfl, x⟩]
            exact pass (by decide) (by decide) _ (u.2.2 nm i j c l)).mono (fun _ _ => id) (by omega)⟩
      · have sj := Honest.party_size j
        have T := ev_and (ev_tagged (k := 1) (j := 1) (by decide) (by decide) i y.1 (code (j, c)) z) (ev_same (p := j = y.2) (rd (r := sized 8) (x := j) (.comp (nth 2) .fst) 7 ⟨rfl, sj⟩)
          (⟨_, _, rfl, ⟨rfl, s₂⟩, s₂⟩ : Ev lib _ y.2 (sized 8) (.num y.2.val) 8) ⟨code_inj, fun e => congrArg code e⟩)
        refine (ex_test (n := 20) (n' := t + 23000) T (fun e => ?_) fun e => ?_).mono (fun _ _ => id) (by omega)
        · rw [show kemUse y r (.encaps nm i j c) = pure r.2.1.2 from if_pos (Prod.ext e.1.2 e.2)]
          exact Nilas.ex_pure ((rd (w := z.snd.snd.snd.snd.fst.snd) _ 13 ⟨by rw [hk.2.1]; rfl, hk.2.2.1⟩).le (by decide))
        · rw [show kemUse y r (.encaps nm i j c) = (fun c : Bytes × PairKey => (c.1, if (i, j) ∈ pairs F.G ∧ toLex (i, j) < toLex y then r.2.2 i j else c.2)) <$>
            ringed (raised PairKey) r.1 (.encaps nm i j c) from if_neg fun x => e ⟨⟨rfl, congrArg Prod.fst x⟩, congrArg Prod.snd x⟩]
          refine (ex_test (n := 0) (ev_tagged (k := 1) (by decide) (by decide) i y.2 _ z) (fun e => absurd e.1 (by decide)) fun _ => Ex.mapBy (m' := 22200) (u.2.1 nm i j c l) fun b => ?_).mono
            (fun _ _ => id) (by omega)
          let v := pair (pair (encIn i j c) z) b.w
          have B : Ev lib v ((i, j) ∈ pairs F.G ∧ toLex (i, j) < toLex y) (sized 2) _ _ := (ev_and (ev_eq (rd (r := sized 2) (x := 1) (.comp .fst (.comp .fst .fst)) 5 ⟨rfl, by decide⟩) (ev_num 1 2))
            (evAfter (c' := ij) (k := 17) ((before_made y).spec i j) rfl)).test (by simp)
          exact (Ev.branch B (fun _ => test_zero) (fun a => ((rd (r := fun _ u => u = b.w.fst) (x := ()) (.comp .fst .snd) 3 rfl).two (ev_get (ev_get
            (rd (.comp (.comp .snd .snd) (.comp ringCode (.comp .snd .fst))) 13 hk.2.2.2) (rd (r := sized 8) (x := i) (.comp (nth 1) (.comp .fst .fst)) 7 ⟨rfl, Honest.party_size i⟩))
            (rd (r := sized 8) (x := j) (.comp (nth 2) (.comp .fst .fst)) 9 ⟨rfl, sj⟩))).as fun _ ⟨_, _, e₁, a₁, a₂⟩ => by
              subst e₁ a₁ a₂; rw [if_pos a, b.ok.1]; exact ⟨rfl, b.ok.2⟩) fun a => ev_snd (by rw [if_neg a]; exact b.ok)).le (by decide)
      · rw [show kemUse y r (.decaps nm i j c) = (fun o : Option PairKey => o.getD 0) <$> call (R := Beyond F.G PairKey) (.inr c) from if_pos e.2]
        have a := toll_mono g (show 2 ^ 15 + 3 ≤ 2 ^ 16 by decide)
        exact (Ex.mapBy (m' := 300) (request_ex hζ (rd (r := sized (2 ^ 15)) (x := c) _ 5 ⟨rfl, l⟩) (B := 2 ^ 16) (by decide)) fun b => by
          obtain ⟨_ | o, _, rfl, _⟩ := b
          · exact ⟨_, _, run_else rfl (run_quote lib _ _), rfl, by omega⟩
          · exact ⟨_, _, run_then (x := code (some o)) rfl nofun rfl, rfl, by omega⟩).mono (fun _ _ => id) (by omega))
    fun n B l => beyond_made.spec _ kept x.W w n B l
  refine ⟨fun ζ hζ => ⟨?_, pointwise_marked (e ▸ plain_euf) (e ▸ show eufAns.simple by decide) (marked (β := PairKey))⟩,
    ((kem_plays A y).trans (cca_fitted kit ht fun a c s l l' => ?_)).le⟩
  · have := (C ζ hζ).1
    rwa [show x.qS * (0 + F.N * ζ (2 ^ 16)) + x.l * (F.N ^ 2 * (0 + ζ (2 ^ 16))) = F.N * (x.qS + x.l * F.N) * ζ (2 ^ 16) by ring] at this
  have := same_beyond ((C 0 fun _ _ _ => le_rfl).2 (a, c, s) (by
    have := key_size s; change (code a).size + ((code c).size + (code s).size + 1) + 1 ≤ _; unfold Small at l l'; omega))
  rwa [show fitted (a, c, s) = (a, c, s) by simp only [fitted, clamp, if_pos l, if_pos l']] at this
end Cost.Flurry.Honest
