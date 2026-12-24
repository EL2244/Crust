import Cost.Proof.Flurry.Listing
/-! # Join and the certificate as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry
namespace Front
open Classical Common _root_.Flurry _root_.Flurry.Setup Val Cost.Mldsa Cost.Ladder Finset Function
open _root_.Nilas (stock)
open Cost.Short (pairOf)
open Cost.Nilas (lib Little world keyPair entries depth)
open Cost.Nilas.Core (nth setAt setVal run_setAt)
open Cost.Range (toll library wire toll_mono)
open Data (code)
open Cost.Range (onH bare rd ev_get ev_and ev_not ev_same ev_left ev_le up_num toll_ge ev_load ev_store ev_none maybe_code)
open Cost.Nilas (ex_then ex_pure ex_if ex_opt code_pair code_some size_nat code_of_sized size_fn)
variable {F : Form} [Fine F] {Q τ α β : Type} {R : Q → Type} {J : Port Q R} {v w : Val} {c c' : Code} {n m b k W W' γ s σ κ : ℕ} {strict : Bool} {core look head extra : Code}

omit [Fine F] in
theorem ex_table {f : Fin k → Prog Q R α} {r : Rep α} (hk : k ≤ 128) (h : ∀ i : Fin k, Ex lib 0 J (pair v (code i)) (f i) r c m) :
    Ex lib 0 J v (each k f) (table r) (times (.num k) (.num 0) (eachBody c)) (k * (m + 60) + 30) := by
  have : k.size ≤ 8 := Nat.size_le.2 (by omega)
  refine (Ex.each (N := k) (s := fun _ => r) (hk := up_num le_rfl) (h := fun i => i.ok.1 ▸ h i.a)).mono (fun _ _ => id) ?_
  have := Nat.mul_le_mul_left k (show m + 4 * k.size + 28 ≤ m + 60 by omega); omega
omit [Fine F] in
theorem each_still {σ' : Type} : ∀ {k : ℕ} {f : Fin k → Act σ' R α} (g : Fin k → σ' → Prog Q R α), (∀ i s, (f i).run s = (fun a => (some a, s)) <$> g i s) →
    ∀ s, (each k f).run s = (fun a => (some a, s)) <$> each k (g · s)
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, e, s => by
    rw [each_succ_run, act_run_bind, e, bind_map_left]
    change _ = _ <$> (g 0 s >>= fun a => each k (fun i => g i.succ s) >>= fun v => pure (Fin.cons a v : Fin (k + 1) → α))
    rw [_root_.map_bind]
    refine congrArg _ (funext fun a => (act_run_bind ..).trans ?_)
    rw [each_still (fun i => g i.succ) fun i => e i.succ, bind_map_left, _root_.map_bind]; rfl
/-- A loop of signature tests at the places that `Y` picks. The test runs on (the context, a place), and so does the code for the string and the signature. -/
theorem passes_loop {X : Server F R τ} {T : ℕ → Rep τ} (P : Serves X J T core look head extra W γ s σ κ) {ek own} {Ψ : τ → Prop} {Y : Party F.G → Prop} {_ : DecidablePred Y}
    {y : Party F.G → Bytes} {g : Party F.G → Sig} {m'} (h : ∀ i z, Ev lib (pair (pair v (code i)) z) (Y i) (sized b) c m)
    (h' : ∀ i, Y i → Ev lib (pair v (code i)) (i, y i, g i) (fun x u => u = code x ∧ (code x.2.1).size ≤ big W' + 2 ^ 12 ∧ (code x.2.2).size ≤ W') c' m') :
    Ac J v (At W' (n + 1) ek own (T k) fun j t => j ≤ n * 128 ∧ Ψ t) ((each F.G.N fun i => if Y i then passes i (y i) (g i) else pure () : Move' F _).under X.host) any
      (At W' (n + 1) ek own (T k) fun _ t => Ψ t) (foldCode (places_made F.N few.2).code (.pair (.pair (.num 1) (.num 0)) .snd)
        (turnCode (.ite c (.comp (passesCode look) (.pair (.comp c' .fst) .snd)) (.pair (.pair (.num 1) (.num 0)) .snd))))
      (F.N * (m + m' + 460000300 + 4 * toll γ (big W' + 2 ^ 15) + 30 * big W') + 1300) := by
  have hN := (few (F := F)).2
  refine (au_each hN (fun i => At W' (n + 1) ek own (T k) fun j t => j + i ≤ (n + 1) * 128 ∧ Ψ t) (fun i s w u => ⟨u.1, u.2.1, by have := u.2.2.1; omega, u.2.2.2⟩) (r := any) (a₀ := ()) trivial
    (n := m + m' + 460000100 + 4 * toll γ (big W' + 2 ^ 15) + 30 * big W') fun i j => (au_ite (fun _ z _ => h j z) (fun e => ac_from (h' j e) fun _ ⟨e, l, l'⟩ => e ▸
      ac_passes P j (y j) (g j) l l' (Φ := fun j t => j + (i + 1) ≤ (n + 1) * 128 ∧ Ψ t) (Φ' := fun j t => j + i ≤ (n + 1) * 128 ∧ Ψ t)
        fun _ _ u => ⟨by omega, ⟨by omega, u.2⟩, by omega, u.2⟩) fun _ => (au_pure (r := any) fun _ _ _ => rd (.num 0) 1 trivial).mono keep (fun _ _ => id)
        (fun s w u => ⟨u.1, u.2.1, by have := u.2.2.1; omega, u.2.2.2⟩) le_rfl).mono keep (fun _ _ => id) keep ?_).mono
    (fun s w u => ⟨u.1, u.2.1, by have := u.2.2.1; change _ + F.N ≤ _; omega, u.2.2.2⟩) (fun _ _ _ => trivial) (fun s w u => ⟨u.1, u.2.1, u.2.2.2⟩) (le_of_eq (by ring))
  generalize toll γ (big W' + 2 ^ 15) = a; generalize big W' = a'
  omega
omit [Fine F] in
theorem ev_strict : Ev lib v (strict = true) (sized 2) (.num strict.toNat) 2 := by
  cases strict; exacts [⟨_, _, rfl, ⟨by simp [code], by decide⟩, by decide⟩, ⟨_, _, rfl, ⟨by simp [code], by decide⟩, by decide⟩]
instance : Sized (.num strict.toNat) 2 := ⟨by cases strict <;> decide⟩
theorem join_made (strict : Bool) (core look extra : Code) : Made (70000 + core.size + look.size + extra.size)
    (Plays F strict core look head extra fun W x => 2 ^ 16 ≤ W ∧ ∃ j c, x = .join j c ∧ ∀ i, (code (α := Sig) (c i).2).size ≤ W) := by
  have : Sized extra extra.size := ⟨le_rfl⟩; have : Sized core core.size := ⟨le_rfl⟩; have : Sized look look.size := ⟨le_rfl⟩
  have : Fixed 32 := ⟨⟩
  have hN := (few (F := F)).2
  apply Exists.intro
  refine ⟨fun Q τ R J X T W γ s σ κ P n ek own d v t w x hn hx neat hd ht => ?_, ?_⟩
  · obtain ⟨hW, j, c, rfl, e⟩ := hx
    let u := pair (code (.join j c : Step F)) v
    let S := At W (n + 2) ek own (T n) (top (τ := τ))
    let E := At W (n + 2) ek own (T (n + 2)) (top (τ := τ))
    have here {y k} (i : Party F.G) : Ev lib (pair y (code i)) i (sized 8) .snd (k + 1) := (rd .snd 1 ⟨rfl, party_size i⟩).le (by omega)
    have text {y g k g' k'} {i : Party F.G} (p : Ev lib y c (table (asCode (α := Bytes × Sig))) g k) (p' : Ev lib y i (sized 8) g' k') : Ev lib y (c i).1 (sized (2 ^ 15)) _ _ :=
      (Nilas.Core.code_fst (ev_get p p')).as fun _ x => ⟨x, x ▸ neat i⟩
    have sent {y g k g₁ k₁ g₂ k₂} {a b : Party F.G} (p : Ev lib y () (fun _ z => z = v) g k) (p₁ : Ev lib y a (sized 8) g₁ k₁) (p₂ : Ev lib y b (sized 8) g₂ k₂) :
        Ev lib y (d.sent a b) (maybe (asCode (α := Bytes × PairKey))) _ _ := ev_get (ev_get (ev_nth 2 p fun _ x => x ▸ hd.sent.1) p₁) p₂
    have key {y g k} {o : Option (Bytes × PairKey)} (p : Ev lib y o (maybe asCode) g k) : Ev lib y (o.elim 0 (·.2)) asCode _ _ :=
      ev_case (fun o => o.elim 0 (·.2)) p (code_of_sized (inferInstance : Ev lib y (0 : PairKey) (sized _) _ _)) fun z => Nilas.Core.code_snd (ev_snd z.ok)
    have all (st : Prop) (hst : ∀ {y}, Ev lib y st (sized 2) (.num strict.toNat) 2) (a : Val) (pc : table (asCode (α := Bytes × Sig)) c a) : Ac J (pair u a) (At W (n + 2) ek own (T n) fun i _ => i ≤ n * 128)
        ((need d.h >>= fun h => test (j ∉ F.G.C ∧ j ∉ d.joined ∧ Set.InjOn (fun i => (c i).1) {i | i < j}) >>= fun _ =>
          (each F.G.N fun i => if i < j then passes i ((strings F.G F.kit).pair h (i, j, (c i).1)) (c i).2 else pure ()) >>= fun _ =>
          test (st → ∀ i < j, i ∉ F.G.C → (d.sent i j).map (·.1) = some (c i).1) >>= fun _ =>
          (each F.G.N fun i => if i = j then pure (own j) else if j < i then pure ((d.sent j i).elim 0 (·.2))
            else if st ∧ i ∉ F.G.C then pure ((d.sent i j).elim 0 (·.2)) else Setup.ext (.decaps h i j (c i).1)) >>= fun row =>
          Setup.below (.name j row) >>= fun _ => modify fun d => { d with joined := insert j d.joined } : Move' F Unit).under X.host) (sized 1) E _ _ :=
      have j₀ {y g k} (p : Ev lib y () (fun _ z => z = pair u a) g k) : Ev lib y j (sized 8) (.comp (.comp (nth 1) (.comp .fst .fst)) g) (k + 7 + 1) :=
        p.comp fun _ x => x ▸ rd _ 7 ⟨rfl, party_size j⟩
      have v₀ {y g k} (p : Ev lib y () (fun _ z => z = pair u a) g k) : Ev lib y () (fun _ z => z = v) (.comp (.comp .snd .fst) g) (k + 3 + 1) := p.comp fun _ x => x ▸ rd _ 3 rfl
      have c₀ {y g k} (p : Ev lib y () (fun _ z => z = pair u a) g k) : Ev lib y c (table asCode) (.comp .snd g) (k + 1 + 1) := p.comp fun _ x => x ▸ rd _ 1 pc
      au_bind (r := fun h z => sized 514 h z ∧ h.length ≤ 64) (ac_read (o := fun _ => d.h) (fun _ => rfl) fun _ z _ => (name_ev (v₀ (rd .fst 1 rfl)) hd).as fun _ x => by
          have := hd.h.2; generalize d.h = o at *; cases o; exacts [x, ⟨x.1, x.2, this _ rfl⟩]) (later P (by omega)) fun h =>
        au_bind (au_test fun _ z _ => (ev_and (ev_not (ev_mem ((corrupt_made F).spec _) (j₀ (rd (.comp .fst .fst) 3 rfl))))
          (ev_and (ev_not (ev_mem (ev_nth 3 (v₀ (rd (.comp .fst .fst) 3 rfl)) fun _ x => x ▸ hd.joined) (j₀ (rd (.comp .fst .fst) 3 rfl))))
            ((ev_all le_rfl hN fun i => Ev.le (n := 9000000) (ev_all hN le_rfl fun i' => ev_imp (ev_lt hN (rd (.comp .snd .fst) 3 ⟨rfl, party_size i⟩) (j₀ (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl))) fun _ =>
              ev_imp (ev_lt hN (here (k := 0) i') (j₀ (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl))) fun _ =>
              ev_imp (ev_same (text (c₀ (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl)) (rd (.comp .snd .fst) 3 ⟨rfl, party_size i⟩))
                (text (c₀ (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl)) (here (k := 0) i')) ⟨code_inj, congrArg _⟩) fun _ =>
              ev_same (rd (r := sized 8) (.comp .snd .fst) 3 ⟨rfl, party_size i⟩) (here (k := 0) i') (p := i = i') ⟨code_inj, congrArg _⟩) (by decide +kernel)).test
              (show (∀ i i', i < j → i' < j → (c i).1 = (c i').1 → i = i') ↔ Set.InjOn (fun i => (c i).1) {i | i < j} from ⟨fun x i a i' b => x i i' a b, fun x i i' a b => x a b⟩)))).le (by omega : _ ≤ F.N * (9000000 + 40) + 6000)) (later P (by omega)) fun ok =>
        au_bind (S' := S) ((passes_loop P (v := pair (pair (pair u a) h.w) ok.w) (W' := W) (k := n) (Ψ := fun _ => True) (n := n + 1) (fun i z => ev_lt hN (rd (.comp .snd .fst) 3 ⟨rfl, party_size i⟩) (j₀ (rd (.comp .fst (.comp .fst (.comp .fst .fst))) 7 rfl)))
          fun i _ => ((rd (r := asCode) (x := i) .snd 1 rfl).two (((rd (r := sized 514) (.comp .snd (.comp .fst .fst)) 5 h.ok.1).two (code_pair (code_of_sized (here (k := 0) i))
              (code_pair (code_of_sized (j₀ (rd (.comp .fst (.comp .fst .fst)) 5 rfl))) (code_of_sized (text (c₀ (rd (.comp .fst (.comp .fst .fst)) 5 rfl)) (here (k := 0) i)))))).comp
              (fun _ ⟨_, _, x, x₁, x₂⟩ => x ▸ x₁.1 ▸ x₂ ▸ (pair_made F).spec h.a (i, j, (c i).1) h.ok.2 (neat i)) |>.two
              (Nilas.Core.code_snd (ev_get (c₀ (rd (.comp .fst (.comp .fst .fst)) 5 rfl)) (here (k := 0) i))))).as
            fun _ ⟨_, _, x, x₁, _, _, x₂, x₃, x₄⟩ => ⟨by rw [x, x₁, x₂, x₃.1, x₄]; rfl, (x₃.1 ▸ x₃.2 : (code _).size ≤ 34000).trans (by unfold big; omega), e i⟩).mono
          (S₀ := At W (n + 2) ek own (T n) fun i _ => i ≤ n * 128) (fun _ _ x => ⟨x.1, x.2.1, by have := x.2.2; omega, trivial⟩) (fun _ _ => id) keep (n' := F.N * (460601000 + 4 * toll γ (big W + 2 ^ 15) + 30 * big W) + 1300)
          (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by generalize toll γ (big W + 2 ^ 15) = a; generalize big W = b; omega)) _)) (later P (by omega)) fun _ =>
        au_bind (au_test fun _ z _ => (ev_imp hst fun _ => ev_all hN le_rfl fun i =>
          ev_imp (ev_lt hN (here (k := 0) i) (j₀ (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl))) fun _ =>
          ev_imp (ev_not (ev_mem ((corrupt_made F).spec _) (here (k := 0) i))) fun _ =>
            (sent (v₀ (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl)) (here (k := 0) i) (j₀ (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl))).as
              (r' := maybe fun (y : Bytes × PairKey) u => u = code y ∧ Small y.1) (fun _ x => by
                have := hd.sent.2 i j; generalize d.sent i j = o at *; cases o; exacts [x, ⟨x.1, x.2, this _ rfl⟩]) |>.caseOption (fun o : Option (Bytes × PairKey) => o.map (·.1) = some (c i).1) (ev_false nofun) fun y =>
              (ev_same (x := y.a.1) ((Nilas.Core.code_fst (ev_snd y.ok.1)).as fun _ x => (⟨x, x ▸ y.ok.2⟩ : sized (2 ^ 15) y.a.1 _))
                (text (c₀ (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl)) (rd (.comp .snd .fst) 3 ⟨rfl, party_size i⟩))
                ⟨fun x => congrArg some (code_inj x), fun x => congrArg _ (Option.some.inj x)⟩)).le (by decide +kernel : _ ≤ 10000000)) (later P (by omega)) fun _ =>
        au_bind (r := table asCode) (S' := S) (ac_up (x := fun s => each F.G.N fun i => if i = j then pure (own j) else if j < i then pure ((d.sent j i).elim 0 (·.2))
            else if st ∧ i ∉ F.G.C then pure ((d.sent i j).elim 0 (·.2)) else X.extra (.decaps h.a i j (c i).1) s.2)
          (fun s => by
            rw [(morph_under X.host).each]
            refine each_still (fun i s => if i = j then pure (own j) else if j < i then pure ((d.sent j i).elim 0 (·.2))
              else if st ∧ i ∉ F.G.C then pure ((d.sent i j).elim 0 (·.2)) else X.extra (.decaps h.a i j (c i).1) s.2) (fun i s => ?_) s
            split_ifs <;> first | rfl | simp only [under_run, Setup.ext, up_run, Common.serve_map, Common.serve_call, Server.host, Functor.map_map])
          fun s z x => ex_table (m := κ + 9000) hN fun i =>
            have p₀ : Ev lib (pair (pair (pair (pair (pair (pair (pair u a) h.w) _) _) _) z) (code i)) () (fun _ z => z = pair u a) _ 11 :=
              rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 rfl
            (ex_if' (ev_same (here (k := 0) i) (j₀ p₀) (p := i = j) ⟨code_inj, congrArg _⟩) (fun _ => ex_pure (ev_get (ev_nth 8 (v₀ p₀) fun _ x => x ▸ hd.own) (j₀ p₀))) fun _ =>
              ex_if' (ev_lt hN (j₀ p₀) (here (k := 0) i)) (fun _ => ex_pure (key (sent (v₀ p₀) (j₀ p₀) (here (k := 0) i)))) fun _ =>
              ex_if' (ev_and hst (ev_not (ev_mem ((corrupt_made F).spec _) (here (k := 0) i)))) (fun _ => ex_pure (key (sent (v₀ p₀) (here (k := 0) i) (j₀ p₀)))) fun _ =>
              Ex.from (((((code_pair (code_of_sized (rd (r := sized 514) (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 h.ok.1))
                  (code_pair (code_of_sized (here (k := 0) i)) (code_of_sized (j₀ p₀)))).tag 5 (y := (5, h.a, i, j)) (r' := asCode) fun _ x => x ▸ rfl).two
                ((code_pair (code_of_sized (j₀ p₀)) (code_of_sized (text (c₀ p₀) (here (k := 0) i)))).tag 2 (y := (2, j, (c i).1)) (r' := asCode) fun _ x => x ▸ rfl)).tag 2
                (y := (.decaps h.a i j (c i).1 : Ext F.G F.kit.kem)) (r' := asCode) fun _ ⟨_, _, x, x₁, x₂⟩ => x ▸ x₁ ▸ x₂ ▸ rfl).two (rd (r := T n) (.comp .snd (.comp .snd .fst)) 5 x.2.1))
                fun _ ⟨_, _, x, x₁, x₂⟩ => x ▸ x₁ ▸ P.decaps n h.a i j _ _ _ x₂ h.ok.2 (neat i)).mono (fun _ _ => id) (by
                  rw [show Nat.size 2 = 2 by decide, show Nat.size 5 = 3 by decide]; omega)) (later P (by omega)) fun row =>
        au_bind (ac_from (((code_pair (code_of_sized (j₀ (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))) 9 rfl))) (ev_store hN (rd .snd 1 row.ok))).tag 2
            (y := (.name j row.a : Call F.G)) (r' := asCode) fun _ x => x ▸ rfl).le (by decide +kernel : _ ≤ 20000)) fun _ x => x ▸ ac_below P (x := .name j row.a) (by omega) trivial (le_trans (by
              have := size_fn (f := row.a) (b := 258) fun i => Cost.Small.out _; have := party_size j
              change Nat.size 2 + 1 + ((code j).size + (code row.a).size + 1) + 1 ≤ 2 ^ 16; rw [show Nat.size 2 = 2 by decide]
              have : F.G.N * (258 + 1) ≤ 128 * 259 := Nat.mul_le_mul_right _ hN
              omega) hW)) (later P (by omega)) fun _ =>
        (ac_write (r := sized 1) (S' := At W (n + 2) ek own (T (n + 1)) top) (a := PUnit.unit) (f := fun s => ({ s.1 with joined := insert j s.1.joined }, s.2)) (fun _ => rfl) ⟨rfl, le_rfl⟩ fun s z x =>
          (Short.ev_both (ev_set (r'' := Laid W (n + 2) ek own) (z := { s.1 with joined := insert j s.1.joined }) 3 (rd (r := fun (_ : Unit) t => t = z.fst) (x := ()) (.comp .fst .snd) 3 rfl)
            ((ev_nth 3 (rd (r := Laid W (n + 2) ek own) (.comp .fst .snd) 3 x.1) fun _ x => x.joined).insert (s' := insert j s.1.joined)
              (j₀ (rd (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 rfl)) (by simp)) fun _ _ y q => by
              subst y
              have p := x.1
              exact ⟨p.h, p.vk, p.sent, q, p.signed, p.taken, p.passed, p.ek, p.own⟩) (rd (r := T (n + 1)) (.comp .snd .snd) 3 x.2.1)).as fun _ y => ⟨y.1, y.2, trivial⟩).mono
          keep (fun _ _ => id) (later P (by omega)) le_rfl
    have one := ac_from (((rd (E := lib) (v := u) (r := fun (_ : Unit) z => z = u) (x := ()) .id 1 rfl).two (ev_load (α := Bytes × Sig) (f := c) hN
      (rd (.comp .snd (.comp .snd .fst)) 5 rfl))).le (by decide +kernel : _ ≤ 20000)) fun _ ⟨_, a, e, e', pc⟩ => e ▸ e' ▸ all _ ev_strict a pc
    exact (ac_close one (begun hd ht)).mono (fun _ _ x => ⟨sized_le (by have := (wide_ge (F := F)).2; omega) x.1, x.2.1, x.2.2.1⟩) (by
      refine le_trans ?_ (Nat.le_add_right ..)
      have b := (few (F := F)).1
      clear one all key sent text here
      unfold partFee
      rw [show F.G.N = F.N from rfl]
      generalize big W = y; generalize toll γ (y + 2 ^ 15) = z; generalize F.N = N at b ⊢
      nlinarith [Nat.zero_le (N * y), Nat.zero_le (N * z)])
  · exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
theorem certifiedCode (F : Form) [Fine F] : CertifiedCode F := fun look => by
  have : Sized look look.size := ⟨le_rfl⟩
  have hN := (few (F := F)).2
  have : Sized (.num F.T) 9 := Range.sized_num' (k := 8) (by have := (Fine.out (F := F)).2.1; omega)
  apply Exists.intro
  refine ⟨fun Q τ R J X T core head extra W γ s σ κ P n B ek own d v t w m o e hd ht => ?_, ?_⟩
  · let u := pair (code o) v
    have e' : (code o.f.r).size + ((code o.f.pk).size + ((code o.f.msg).size + ((code (List.ofFn o.f.sig)).size + ((code o.V).size + (code (o.vouches : _ → Sig)).size + 1) + 1) + 1) + 1) + 1 ≤ B := e
    have here {y} (i : Party F.G) : Ev lib (pair y (code i)) i (sized 8) .snd 1 := rd .snd 1 ⟨rfl, party_size i⟩
    let S := At B (n + 1) ek own (T n) fun j t' => j ≤ n * 128 ∧ t' = t
    let E := At B (n + 1) ek own (T n) fun _ t' => t' = t
    have all (a b g : Val) (pa : table asCode (fun j => decide (j ∈ o.V)) a) (pb : table asCode (fun j => decide (j ∈ o.f.r.D)) b) (pg : table (asCode (α := Sig)) o.vouches g) :
        Ac J (pair u (pair a (pair b g))) S ((need d.h >>= fun h => test (o.V ⊆ o.f.r.D ∧ F.G.T ≤ #o.V) >>= fun _ =>
          (each F.G.N fun j => if j ∈ o.V then passes j ((strings F.G F.kit).vouch h o.f.r) (o.vouches j) else pure ()) >>= fun _ => pure () : Move' F Unit).under X.host) (sized 1) E _ _ :=
      have mem {y c k} {D : Finset (Party F.G)} (p : Ev lib y (fun j => decide (j ∈ D)) (table asCode) c k) (j : Party F.G) : Ev lib (pair y (code j)) (j ∈ D) (sized 2) _ _ :=
        (ev_get (ev_left p _) (here j)).as fun _ x => by rw [show _ = _ from x]; by_cases e : j ∈ D <;> simp [e, code, sized, Val.size]
      have down s z (x : S s z) : E s z := ⟨x.1, x.2.1, x.2.2.2⟩
      au_bind (r := fun h z => sized 514 h z ∧ h.length ≤ 64) (ac_read (o := fun _ => d.h) (fun _ => rfl) fun _ z _ => (name_ev (rd (.comp .snd (.comp .fst .fst)) 5 rfl) hd).as fun _ x => by
          have := hd.h.2; generalize d.h = o at *; cases o; exacts [x, ⟨x.1, x.2, this _ rfl⟩]) down fun h =>
        au_bind (au_test fun _ z _ => (ev_and ((ev_all hN le_rfl fun j => ev_imp (mem (rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 pa) j) fun _ =>
            mem (rd (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst)))) 9 pb) j).test (show _ ↔ o.V ⊆ o.f.r.D from ⟨fun x j => x j, fun x j a => x a⟩))
          (ev_le (Range.ev_num F.T 8 (by have := (Fine.out (F := F)).2.1; omega)) ((evCount (g := (· ∈ o.V)) (d := fun _ => ⟨inferInstance⟩) (hn := up_num hN) (h := fun i => i.ok.1 ▸ mem (rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 pa) i.a)).as
            (r' := sized 9) (e' := #o.V) fun _ x => ⟨x.1.trans (congrArg (fun s : Finset _ => num #s) (Finset.ext fun _ => by simp)), x.1 ▸ size_nat (k := 8) (x.2.trans_lt (by decide))⟩))).le (by decide +kernel : _ ≤ 100000)) down fun ok =>
        au_bind (passes_loop P (v := pair (pair (pair u (pair a (pair b g))) h.w) ok.w) (W' := B) (k := n) (Ψ := (· = t)) (n := n) (m' := 40 * B + 400200)
          (fun i z => ev_left (mem (rd (.comp .fst (.comp .snd (.comp .fst .fst))) 7 pa) i) z) fun i _ =>
            (((rd (r := asCode) (x := i) .snd 1 rfl).two ((evAfter ((vouch_made F).spec h.a o.f.r B h.ok.2 (by omega))
              (c' := .pair (.comp .snd (.comp .fst .fst)) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) (k := 17) (by rw [← h.ok.1.1]; rfl)).two
              (ev_get (rd (.comp .snd (.comp .snd (.comp .snd (.comp .fst (.comp .fst .fst))))) 11 pg) (here i)))).as
              fun _ ⟨_, _, x, x₁, _, _, x₂, x₃, x₄⟩ => ⟨by rw [x, x₁, x₂, x₃.1, x₄]; rfl, (x₃.1 ▸ x₃.2 : (code _).size ≤ B + 2 ^ 12).trans (by unfold big; omega),
                (part_le (l := List.ofFn (o.vouches : _ → Sig)) (List.mem_ofFn.2 ⟨i, rfl⟩)).trans (by change (code (o.vouches : _ → Sig)).size ≤ B; omega)⟩).le (by omega)) keep fun _ =>
        au_pure fun _ _ _ => rd (.num 0) 1 ⟨rfl, le_rfl⟩
    have one := ac_from (((rd (E := lib) (v := u) (r := fun (_ : Unit) z => z = u) (x := ()) .id 1 rfl).two ((ev_load (f := fun j => decide (j ∈ o.V)) hN (rd (.comp (nth 4) .fst) 11 rfl)).two
      ((ev_load (f := fun j => decide (j ∈ o.f.r.D)) hN (rd (.comp .fst (.comp .fst .fst)) 5 rfl)).two (ev_load (α := Sig) (f := o.vouches) hN
        (rd (.comp .snd (.comp .snd (.comp .snd (.comp .snd (.comp .snd .fst))))) 11 rfl))))).le (by decide +kernel : _ ≤ 40000))
      fun _ ⟨_, _, e, e', a, _, e₁, pa, b, g, e₂, pb, pg⟩ => e ▸ e' ▸ e₁ ▸ e₂ ▸ all a b g pa pb pg
    have two := (ac_close one (d := d) (t := t) (w := pair v w) ⟨hd.mono le_rfl (by omega), ht, hd.passed.1, rfl⟩).after (v := pair (code o) (pair v w))
      (c' := .pair (.pair .fst (.comp .fst .snd)) .snd) (k := 7) rfl
    have three : Ex lib 0 J (pair (code o) (pair v w)) (((certified (strings F.G F.kit) o).run d).serve X.host t >>= pure) (fun y z => sized 2 (y.1.1.isSome : Prop) z.fst ∧
        Laid B (n + 1) ek own y.1.2 z.snd ∧ y.2 = t) _ _ := ex_then two fun y => ex_pure ((((rd (r := asCode) (x := y.a.1.1) (w := y.w.fst) (.comp .fst .snd) 3 y.ok.1.1).branch
          (p := y.a.1.1.isSome) (e := (y.a.1.1.isSome : Prop)) (r := sized 2) (fun _ x => by rw [show _ = _ from x]; cases y.a.1.1 <;> simp [code]) (fun x => ev_true x) fun x => ev_false x).two
          (rd (r := Laid B (n + 1) ek own) (.comp .fst (.comp .snd .snd)) 5 y.ok.2.1)).as fun _ ⟨_, _, x, p, p'⟩ => x ▸ ⟨p, p', y.ok.2.2.2⟩)
    rw [bind_pure] at three
    refine three.mono (fun _ _ => id) ?_
    clear three two one all
    have b : B ≤ big B := by unfold big; omega
    unfold frontFee
    generalize big B = y at b ⊢; generalize toll γ (y + 2 ^ 15) = z; generalize F.N = N
    rw [show max 2 1 = 2 from rfl]
    nlinarith [Nat.mul_le_mul_left N b, Nat.zero_le (N * y), Nat.zero_le (N * z), Nat.zero_le N]
  · exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
theorem tag_ev (a j : ℕ) (ha : a < 32) (hj : j < 32) (y v z : Val) : Ev lib (pair (pair (pair (num a) y) v) z) (a = j) (sized 2) (ap .eq (.comp .fst (.comp .fst .fst)) (.num j)) 30 :=
  (ev_same (rd (r := sized 6) (x := a) (.comp .fst (.comp .fst .fst)) 5 ⟨rfl, size_nat (k := 5) ha⟩) (Range.ev_num j 5 hj) ⟨num.inj, congrArg _⟩).le (by decide)
omit [Fine F] in
theorem ex_yes {Y : Prop} {p : Prog Q R α} {r : Rep α} {c''} (h : Ev lib v Y (sized b) c m) (y : Y) (h' : Ex lib 0 J v p r c' n) : Ex lib 0 J v p r (.ite c c' c'') (m + n + 1) := by
  obtain ⟨u, j, e, x, l⟩ := h.out
  exact (ex_pos e (fun z => (test_zero x).1 z y) h').mono (fun _ _ => id) (by omega)
omit [Fine F] in
theorem ex_no {Y : Prop} {p : Prog Q R α} {r : Rep α} {c''} (h : Ev lib v Y (sized b) c m) (y : ¬ Y) (h' : Ex lib 0 J v p r c'' n) : Ex lib 0 J v p r (.ite c c' c'') (m + n + 1) := by
  obtain ⟨u, j, e, x, l⟩ := h.out
  exact (ex_zero ((test_zero x).2 y ▸ e) h').mono (fun _ _ => id) (by omega)
omit [Fine F] in
theorem ev_yes {Y : Prop} {x : α} {r : Rep α} {c''} (h : Ev lib v Y (sized b) c m) (y : Y) (h' : Ev lib v x r c' n) : Ev lib v x r (.ite c c' c'') (m + n + 1) :=
  (h.branch (m'' := 0) (fun _ => test_zero) (fun _ => h') fun e => absurd y e).le (by omega)
omit [Fine F] in
theorem ev_no {Y : Prop} {x : α} {r : Rep α} {c''} (h : Ev lib v Y (sized b) c m) (y : ¬ Y) (h' : Ev lib v x r c'' n) : Ev lib v x r (.ite c c' c'') (m + n + 1) :=
  (h.branch (m' := 0) (fun _ => test_zero) (fun e => absurd e y) fun _ => h').le (by omega)
abbrev onTag (j : ℕ) (c rest : Code) : Code := .ite (ap .eq (.comp .fst (.comp .fst .fst)) (.num j)) c rest
abbrev passing (core g : Code) : Code := closeCode (acBind (.pair (.ite g (.pair (.num 1) (.num 0)) (.num 0)) .snd) (.comp (belowCode core) (.pair (.comp (.comp .fst .fst) .fst) .snd)))
/-- The test at Offer and Enter: the list has this name, and the party has joined. `c` gives the party. -/
abbrev admitted (c : Code) : Code := .ite (ap .eq (.comp (nth 0) (.comp .snd .fst)) (.pair (.num 1) (.comp .fst (.comp .snd (.comp .fst .fst))))) (ap .get (.comp (nth 3) (.comp .snd .fst)) c) (.num 0)
theorem admitted_ev {ek own} {d : Board F} (hd : Laid W n ek own d v) {x z : Val} {g : Bytes} {i : Party F.G} (e : x.snd.fst = code g) (l : (code g).size ≤ W)
    (h : Ev lib (pair (pair x v) z) i (sized 8) c 9) : Ev lib (pair (pair x v) z) (d.h = some g ∧ i ∈ d.joined) (sized 2) (admitted c) (W + 1000) :=
  (ev_and (ev_same (x := d.h) (y := some g) (a := 517) (b := W + 3) (ev_nth 0 (rd (r := fun (_ : Unit) t => t = v) (x := ()) (.comp .snd .fst) 3 rfl) fun _ y => ⟨y ▸ hd.h.1, by
      rw [y, hd.h.1]; have := hd.h.2; generalize d.h = o at *
      cases o; exacts [by decide, size_tag le_rfl (sized_pack (a := 514).2 ⟨rfl, by have := this _ rfl; omega⟩).2]⟩)
    (rd (.pair (.num 1) (.comp .fst (.comp .snd (.comp .fst .fst)))) 10 (w := pair (num 1) x.snd.fst) ⟨by rw [e]; rfl, size_tag le_rfl (e ▸ l)⟩) ⟨code_inj, congrArg _⟩)
    (ev_mem (ev_nth 3 (rd (r := fun (_ : Unit) t => t = v) (x := ()) (.comp .snd .fst) 3 rfl) fun _ y => y ▸ hd.joined) h)).le (by omega)
theorem frontCode (F : Form) [Fine F] (strict : Bool) : FrontCode F strict := fun core look head extra => by
  obtain ⟨c₁, h₁, s₁⟩ := list_made (F := F) (strict := strict) (core := core) (look := look) (head := head) extra
  obtain ⟨c₂, h₂, s₂⟩ := join_made (F := F) (head := head) strict core look extra
  obtain ⟨c₃, h₃, s₃⟩ := vouching_made (F := F) (strict := strict) (look := look) core head extra
  obtain ⟨c₄, h₄, s₄⟩ := other_made (F := F) (strict := strict) (core := core) (look := look) (head := head) extra
  have : Sized core core.size := ⟨le_rfl⟩
  have : Sized c₁ _ := ⟨s₁⟩; have : Sized c₂ _ := ⟨s₂⟩; have : Sized c₃ _ := ⟨s₃⟩; have : Sized c₄ _ := ⟨s₄⟩
  refine ⟨.comp (onTag 16 c₁ (onTag 17 c₂ (onTag 18 c₃ (onTag 19 c₄ (passing core (onTag 4 (admitted (.comp .snd (.comp .snd (.comp .fst .fst))))
    (onTag 13 (admitted (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst))))) (.num 1)))))))) (.pair (.pair .fst (.comp .fst .snd)) .snd),
    fun Q τ R J X T W γ s σ κ P hW n ek own d v t w x hn hx neat brief hd ht => ?_, Sized.out.trans (by norm_num [wd_eq, size_log]; omega)⟩
  have fee := fee_ge (F := F) (W := W) (γ := γ) (s := s) (σ := σ) (κ := κ)
  have up : partFee F.N W γ s σ κ + 1000 ≤ frontFee F.N W γ s σ κ := by
    rw [partFee, frontFee, Nat.add_assoc _ 1000000]; exact Nat.add_le_add_left (by decide) _
  refine Ex.mono (Ex.after (n := partFee F.N W γ s σ κ + (if isList x then F.N ^ 2 * (σ + κ + 2 ^ 23) else 0) + 300) ?_ (k := 7) rfl) (fun _ _ => id) (by
    generalize partFee F.N W γ s σ κ = a at *; generalize frontFee F.N W γ s σ κ = b at *; clear fee; omega)
  have no (j a : ℕ) (ha : a < 32) (hj : j < 32) (e : a ≠ j) {y p r c rest k} (h : Ex lib 0 J (pair (pair (pair (num a) y) v) (pair v w)) p r rest k) :
      Ex (α := (Move.Reply x × Board F) × τ) lib 0 J (pair (pair (pair (num a) y) v) (pair v w)) p r (onTag j c rest) (30 + k + 1) := ex_no (tag_ev a j ha hj ..) e h
  have yes (a : ℕ) (ha : a < 32) {y p r c rest k} (h : Ex lib 0 J (pair (pair (pair (num a) y) v) (pair v w)) p r c k) :
      Ex (α := (Move.Reply x × Board F) × τ) lib 0 J (pair (pair (pair (num a) y) v) (pair v w)) p r (onTag a c rest) (30 + k + 1) := ex_yes (tag_ev a a ha ha ..) rfl h
  have small {k z : ℕ} (h : k ≤ s + 4 * W + 3300) : k ≤ partFee F.N W γ s σ κ + z + 300 :=
    le_trans (le_trans h (by omega)) ((fee.trans (Nat.le_add_right _ z)).trans (Nat.le_add_right ..))
  clear fee up
  rcases x with y | ⟨h, vk, ek'⟩ | ⟨j, c⟩ | j | ⟨i, y⟩
  · have sz : (code y).size ≤ W := brief
    let g := onTag 4 (admitted (.comp .snd (.comp .snd (.comp .fst .fst)))) (onTag 13 (admitted (.comp .fst (.comp .snd (.comp .snd (.comp .fst .fst))))) (.num 1))
    have all (a : ℕ) (u : Val) (e : code y = pair (num a) u) (ha : a < 16) {p : Prop} (tm : p → Tame y)
        (hr : ∀ r : y.Reply, code (α := y.Reply) r = Data.code (self := instDataOption) r) (h : ∀ z, Ev lib (pair (pair (pair (num a) u) v) z) p (sized 2) g (4 * W + 2000)) :
        Ex lib 0 J (pair (pair (code y) v) (pair v w)) (((test p >>= fun _ => Setup.below y : Move' F _).run d).serve X.host t)
          (fun r z => sized (α := y.Reply) (wide F) r.1.1 z.fst ∧ Laid W (n + 2) ek own r.1.2 z.snd.fst ∧ T (n + 2) r.2 z.snd.snd)
          (onTag 16 c₁ (onTag 17 c₂ (onTag 18 c₃ (onTag 19 c₄ (passing core g)))))
          (partFee F.N W γ s σ κ + (if isList (.core y : Step F) then F.N ^ 2 * (σ + κ + 2 ^ 23) else 0) + 300) := by
      have z := passed_on P hn sz tm hd ht hr (g := g) (by rw [e]; exact h)
      rw [e] at z ⊢
      exact (no 16 a (by omega) (by decide) (by omega) (no 17 a (by omega) (by decide) (by omega) (no 18 a (by omega) (by decide) (by omega)
        (no 19 a (by omega) (by decide) (by omega) z)))).mono (fun _ _ => id) (small (by omega))
    have plain (a : ℕ) (u : Val) (e : code y = pair (num a) u) (ha : a < 16) (h4 : a ≠ 4) (h13 : a ≠ 13) (tm : Tame y) :=
      all a u e ha (fun _ => tm) (reply_code tm) fun z => (ev_no (tag_ev a 4 (by omega) (by decide) ..) h4 (ev_no (tag_ev a 13 (by omega) (by decide) ..) h13 (ev_true trivial))).le (by omega)
    cases y <;> first | exact absurd rfl hx | exact neat.elim | skip
    case offer g i => exact all 4 _ rfl (by decide) (p := d.h = some g ∧ i ∈ d.joined) (fun y => hd.h.2 g y.1) (fun _ => rfl) fun z => (ev_yes (tag_ev 4 4 (by decide) (by decide) ..) rfl
      (admitted_ev hd rfl ((le_pair (le_pair sz).2).1) ((rd _ 7 ⟨rfl, party_size i⟩).le (by decide)))).le (by omega)
    case enter g i r ds sum tg => exact all 13 _ rfl (by decide) (p := d.h = some g ∧ i ∈ d.joined) (fun y => hd.h.2 g y.1) (fun _ => rfl) fun z => (ev_no (tag_ev 13 4 (by decide) (by decide) ..) (by decide)
      (ev_yes (tag_ev 13 13 (by decide) (by decide) ..) rfl (admitted_ev hd rfl ((le_pair (le_pair sz).2).1) (rd _ 9 ⟨rfl, party_size i⟩)))).le (by omega)
    all_goals exact plain _ _ rfl (by simp) (by simp) (by simp) neat
  · exact (yes 16 (by decide) (h₁ Q τ R J X T W γ s σ κ P n ek own d v t w _ hn ⟨_, _, _, rfl⟩ neat hd ht)).mono (fun _ _ => id) (by
      generalize partFee F.N W γ s σ κ + _ = a; clear small; omega)
  · exact (no 16 17 (by decide) (by decide) (by decide) (yes 17 (by decide) (h₂ Q τ R J X T W γ s σ κ P n ek own d v t w _ hn ⟨hW, _, _, rfl, brief⟩ neat hd ht))).mono (fun _ _ => id) (by
      generalize partFee F.N W γ s σ κ + _ = a; clear small; omega)
  · exact (no 16 18 (by decide) (by decide) (by decide) (no 17 18 (by decide) (by decide) (by decide) (yes 18 (by decide)
      (h₃ Q τ R J X T W γ s σ κ P n ek own d v t w _ hn ⟨_, rfl, brief⟩ neat hd ht)))).mono (fun _ _ => id) (by generalize partFee F.N W γ s σ κ + _ = a; clear small; omega)
  · exact (no 16 19 (by decide) (by decide) (by decide) (no 17 19 (by decide) (by decide) (by decide) (no 18 19 (by decide) (by decide) (by decide) (yes 19 (by decide)
      (h₄ Q τ R J X T W γ s σ κ P n ek own d v t w _ hn ⟨_, _, rfl, brief⟩ neat hd ht))))).mono (fun _ _ => id) (by generalize partFee F.N W γ s σ κ + _ = a; clear small; omega)
end Front
export Front (frontCode certifiedCode)
end Cost.Flurry
