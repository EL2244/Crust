import Cost.Proof.Flurry.Front
/-! # The list as code -/
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option synthInstance.maxSize 16000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8000
namespace Cost.Flurry.Front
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
theorem ev_lt {i j : Fin k} {m'} (hk : k ≤ 128) (h : Ev lib v i (sized 8) c m) (h' : Ev lib v j (sized 8) c' m') :
    Ev lib v (i < j) (sized 2) (.ite (.ite (ap .sub c' c) (.num 0) (.num 1)) (.num 0) (.num 1)) (m + m' + 30) :=
  ((ev_not (ev_le (x := j.val) (y := i.val) (h'.as fun _ => id) (h.as fun _ => id))).test not_le).le (by omega)
omit [Fine F] in
theorem ev_ite {p : Prop} {_ : Decidable p} {x y : α} {r : Rep α} {c'' m' m''} (h : Ev lib v p (sized b) c m) (h' : p → Ev lib v x r c' m') (h'' : ¬ p → Ev lib v y r c'' m'') :
    Ev lib v (if p then x else y) r (.ite c c' c'') (m + m' + m'' + 1) :=
  (h.branch (fun _ => test_zero) (fun e => (h' e).as fun _ u => by rwa [if_pos e]) fun e => (h'' e).as fun _ u => by rwa [if_neg e]).le (by omega)
abbrev made : Rep ((Bytes × PairKey) × Option Sig) := both (fun y z => z = code y ∧ Small y.1) (sized (2 ^ 17))
theorem list_made (extra : Code) : Made (30000 + 2 * extra.size) (Plays F strict core look head extra fun _ x => ∃ h vk ek, x = .list h vk ek) := by
  have : Sized extra extra.size := ⟨le_rfl⟩
  have hN := (few (F := F)).2
  apply Exists.intro
  refine ⟨fun Q τ R J X T W γ s σ κ P n ek own d v t w x hn hx neat hd ht => ?_, ?_⟩
  · obtain ⟨h, vk', ek', rfl⟩ := hx
    obtain ⟨l, sm⟩ := neat
    let u := pair (code (.list h vk' ek' : Step F)) v
    let S := At W (n + 2) ek own (T n) (top (τ := τ))
    have h₀ : sized 514 h (code h) := sized_pack.2 ⟨rfl, by omega⟩
    have tables : Ev lib u () (fun _ z => ∃ a a', z = pair u (pair a a') ∧ table (asCode (α := Instance)) vk' a ∧ table asCode ek' a') _ _ :=
      ((rd (r := fun (_ : Unit) z => z = u) (x := ()) .id 1 rfl).two ((ev_load (α := Instance) (f := vk') hN (rd (.comp (nth 2) .fst) 7 rfl)).two
        (ev_load (f := ek') hN (rd (.comp .snd (.comp .snd (.comp .snd .fst))) 7 rfl)))).as fun _ ⟨_, _, e, e₁, a, a', e₂, p, p'⟩ => ⟨a, a', by rw [e, e₁, e₂], p, p'⟩
    let D := Held (Laid W (n + 2) ek own : Rep (Board F))
    have body (a a') (pe : table asCode ek' a') (e : D) (ok : Val) (i j : Party F.G) : Ac J (pair (pair (pair (pair (pair u (pair a a')) e.w) ok) (code i)) (code j)) S
        ((if i ∉ F.G.C ∧ i < j then Setup.ext (.encaps h i j (if j ∈ F.G.C then ek' j else ek j)) >>= fun c => signs i ((strings F.G F.kit).pair h (i, j, c.1)) >>= fun g => pure (some (c, g))
          else pure none : Move' F _).under X.host) (maybe made) S _ _ :=
      let y' := pair (pair (pair (pair (pair u (pair a a')) e.w) ok) (code i)) (code j)
      have i' (z) : Ev lib (pair y' z) i (sized 8) (.comp .snd (.comp .fst .fst)) 5 := rd _ 5 ⟨rfl, party_size i⟩
      have j' (z) : Ev lib (pair y' z) j (sized 8) (.comp .snd .fst) 3 := rd _ 3 ⟨rfl, party_size j⟩
      have named : Ev lib y' () (fun _ z => z = code (5, h, i, j)) _ _ := (rd (r := asCode) (x := (h, i, j))
        (.pair (.comp (nth 1) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) (.pair (.comp .snd .fst) .snd)) 21 rfl).tag 5 fun _ e => by rw [show _ = _ from e]; rfl
      have key : Ev lib y' (Setup.Ext.encaps (K := F.kit.kem) h i j (if j ∈ F.G.C then ek' j else ek j)) (fun x z => z = code x ∧ Small (if j ∈ F.G.C then ek' j else ek j)) _ _ :=
        (named.two (((rd (r := asCode) (x := i) (.comp .snd .fst) 3 rfl).two ((rd (r := asCode) (x := j) .snd 1 rfl).two (ev_ite (r := fun e z => z = code e ∧ Small e)
          (ev_mem ((corrupt_made F).spec _) (rd (r := sized 8) .snd 1 ⟨rfl, party_size j⟩))
          (fun _ => (ev_get (rd (.comp .snd (.comp .snd (.comp .fst (.comp .fst (.comp .fst .fst))))) 11 pe) (rd (r := sized 8) .snd 1 ⟨rfl, party_size j⟩)).as fun _ x => ⟨x, sm j⟩)
          fun _ => ev_get (ev_nth 7 (rd (.comp .snd (.comp .fst (.comp .fst .fst))) 7 e.ok) fun _ x => x.ek) (rd (r := sized 8) .snd 1 ⟨rfl, party_size j⟩)))).tag 1
          (y := ()) (r' := fun _ z => z = encIn i j (if j ∈ F.G.C then ek' j else ek j) ∧ Small (if j ∈ F.G.C then ek' j else ek j))
          fun _ ⟨_, _, e, e₁, _, _, e₂, e₃, e₄⟩ => ⟨by rw [e, e₁, e₂, e₃, e₄.1]; rfl, e₄.2⟩)).tag 1 fun _ ⟨_, _, e, e₁, e₂⟩ => ⟨by rw [e, e₁, e₂.1]; rfl, e₂.2⟩
      au_ite (fun _ z _ => ev_and (ev_not (ev_mem ((corrupt_made F).spec _) (i' z))) (ev_lt hN (i' z) (j' z)))
        (fun _ => au_bind (ac_from key fun _ ⟨e, x⟩ => e ▸ ac_ext P fun s z p => P.encaps n h i j _ s z p l x) keep fun ct =>
          au_bind (ac_from (r' := fun (y : Party F.G × Bytes) z => z = code y ∧ (code y.2).size ≤ 34000) (y := (i, (strings F.G F.kit).pair h (i, j, ct.a.1)))
            (((rd (r := asCode) (x := i) (.comp .snd (.comp .fst .fst)) 5 rfl).two (evAfter ((pair_made F).spec h (i, j, ct.a.1) l ct.ok.2)
              (c' := .pair (.comp (nth 1) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))))
                (.pair (.comp .snd (.comp .fst .fst)) (.pair (.comp .snd .fst) (.comp .fst .snd)))) (k := 31) (by rw [ct.ok.1]; rfl))).as
              fun _ ⟨_, _, e, p, p'⟩ => ⟨by rw [e, p, p'.1]; rfl, p'.1 ▸ p'.2⟩) fun _ ⟨e, x⟩ => e ▸ ac_signs P _ _ x (by unfold big; omega)) keep fun g =>
          au_pure fun _ z _ => (Short.ev_both (rd (.comp .snd (.comp .fst .fst)) 5 ct.ok) (rd (.comp .snd .fst) 3 g.ok)).tag 1 fun _ x => ⟨rfl, x⟩)
        fun _ => au_pure fun _ z _ => rd (.num 0) 1 rfl
    have cell {out : Party F.G → Party F.G → Option ((Bytes × PairKey) × Option Sig)} {z c k} (p : Ev lib z out (table (table (maybe made))) c k) (i j : Party F.G) :
        Ev lib (pair (pair z (code i)) (code j)) (out i j) (maybe made) _ _ :=
      ev_get (ev_get (ev_left (ev_left p _) _) (rd (r := sized 8) (.comp .snd .fst) 3 ⟨rfl, party_size i⟩)) (rd (r := sized 8) .snd 1 ⟨rfl, party_size j⟩)
    have write (a a') (pv : table (asCode (α := Instance)) vk' a) (e ok : Val) (out : Held (table (table (maybe made)) : Rep (Party F.G → Party F.G → _))) (s z) (x : S s z) :
        Ev lib (pair (pair (pair (pair (pair u (pair a a')) e) ok) out.w) z)
          (({ s.1 with h := some h, vk := fun i => if i ∈ F.G.C then vk' i else s.1.vk i, sent := fun i j => (out.a i j).map (·.1) } : Board F), s.2) S _ _ :=
      let y' := pair (pair (pair (pair u (pair a a')) e) ok) out.w
      have o' : Ev lib (pair y' z) out.a (table (table (maybe made))) (.comp .snd .fst) 3 := rd _ 3 out.ok
      have a₁ : Ev lib (pair y' z) (fun i => if i ∈ F.G.C then vk' i else s.1.vk i) (table (asCode (α := Instance))) _ _ := ev_table hN fun i =>
        ev_ite (ev_mem ((corrupt_made F).spec _) (rd (r := sized 8) .snd 1 ⟨rfl, party_size i⟩))
          (fun _ => ev_get (rd (.comp .fst (.comp .snd (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 13 pv) (rd (r := sized 8) .snd 1 ⟨rfl, party_size i⟩))
          fun _ => ev_get (ev_nth 1 (rd (.comp .fst (.comp .snd .fst)) 5 x.1) fun _ x => x.vk) (rd (r := sized 8) .snd 1 ⟨rfl, party_size i⟩)
      have a₂ : Ev lib (pair y' z) (fun i j => (out.a i j).map (·.1)) (table (table (maybe (asCode (α := Bytes × PairKey))))) _ _ := ev_table hN fun i => ev_table hN fun j =>
        (cell o' i j).caseOption (fun o => o.map (·.1)) (rd (.num 0) 1 rfl) fun g => (rd (r := asCode) (x := g.a.1) (w := g.w.fst) (.comp .fst .snd) 3 g.ok.1.1).tag 1 fun _ x => ⟨rfl, x⟩
      have sm' (i j) : ∀ y ∈ (out.a i j).map (·.1), Small y.1 := by
        have := out.ok i j; generalize out.a i j = o at *
        rintro _ e; obtain ⟨g, rfl, rfl⟩ := Option.mem_map.1 e; exact this.2.1.2
      (Short.ev_both (r := Laid W (n + 2) ek own) (((code_some (rd (r := asCode) (x := h) (.comp (nth 1) (.comp .fst (.comp .fst (.comp .fst (.comp .fst (.comp .fst .fst)))))) 15 rfl)).two
        (a₁.two (a₂.two (rd (r := fun (_ : Unit) t => t = z.fst.snd.snd.snd) (x := ()) (.comp .snd (.comp .snd (.comp .snd (.comp .fst .snd)))) 9 rfl)))).as
          fun _ ⟨_, _, e, e₁, _, _, e₂, e₃, _, _, e₄, e₅, e₆⟩ => by
            subst e e₁ e₂ e₄ e₆
            have p := x.1
            exact ⟨⟨rfl, fun _ y => Option.some.inj y ▸ l⟩, e₃, ⟨e₅, sm'⟩, p.joined, p.signed, p.taken, p.passed, p.ek, p.own⟩) (rd (.comp .snd .snd) 3 x.2.1)).as fun _ y => ⟨y.1, y.2, trivial⟩
    have reply (y : Val) (out : Held (table (table (maybe made)) : Rep (Party F.G → Party F.G → _))) (g z) :
        Ev lib (pair (pair (pair y out.w) g) z) (fun i j => (out.a i j).map fun y => (y.1.1, y.2)) (sized (wide F - 3)) _ _ :=
      have o' : Ev lib (pair (pair (pair y out.w) g) z) out.a (table (table (maybe made))) (.comp .snd (.comp .fst .fst)) 5 := rd _ 5 out.ok
      have sz (i j) : (code ((out.a i j).map fun y => (y.1.1, y.2))).size ≤ 2 ^ 18 := by
        have := out.ok i j; generalize out.a i j = o at *
        cases o with
        | none => decide
        | some g =>
          have a : (code g.1.1).size ≤ 2 ^ 15 := this.2.1.2
          have b : (code g.2).size ≤ 2 ^ 17 := this.2.2.1 ▸ this.2.2.2
          change 2 + ((code g.1.1).size + (code g.2).size + 1) + 1 ≤ _; omega
      (ev_store (f := fun i j => (out.a i j).map fun y => (y.1.1, y.2)) hN (ev_table hN fun i => ev_store (f := fun j => (out.a i j).map fun y => (y.1.1, y.2)) hN (ev_table hN fun j =>
        (cell o' i j).caseOption (r' := asCode) (fun o => o.map fun y => (y.1.1, y.2)) (rd (.num 0) 1 rfl) fun g =>
          code_some (code_pair (rd (r := asCode) (x := g.a.1.1) (w := g.w.fst.fst) (.comp .fst (.comp .fst .snd)) 5 (by rw [g.ok.1.1]; rfl)) (rd (r := asCode) (x := g.a.2) (w := g.w.snd) (.comp .snd .snd) 3 g.ok.2.1))))).as
        fun _ e => ⟨e, e ▸ (size_fn fun i => size_fn (sz i)).trans (by
          exact Nat.le_sub_of_add_le (show F.N * (F.N * (2 ^ 18 + 1) + 1 + 1) + 1 + 3 ≤ (F.N + 4) ^ 2 * 2 ^ 19 by nlinarith))⟩
    have all (a a') (pv : table (asCode (α := Instance)) vk' a) (pe : table asCode ek' a') : Ac J (pair u (pair a a')) S
        ((host (strings F.G F.kit) strict ek own (.list h vk' ek') : Move' F _).under X.host) (sized (wide F - 3)) (At W (n + 2) ek own (T (n + 2)) top) _ _ :=
        au_bind (r := fun e z => Laid W (n + 2) ek own e z) (S' := S) (ac_read (o := fun s => some s.1) (fun _ => rfl) fun s z x =>
          ((rd (r := Laid W (n + 2) ek own) (.comp .fst .snd) 3 x.1).tag 1 fun _ x => ⟨rfl, x⟩)) (later P (by omega)) fun e =>
        au_bind (au_test fun _ z _ => ev_and (ev_none (ev_nth 0 (rd (.comp .snd .fst) 3 e.ok) fun _ x => x.h.1))
          ((ev_not ((ev_nth (r := fun (_ : Unit) z => z = at' 5 e.w) (x := ()) 5 (rd (r := fun (_ : Unit) z => z = e.w) (x := ()) (.comp .snd .fst) 3 rfl) fun _ x => x ▸ rfl).op .get (k := 1028)
            (z := Taken e.a h) (r'' := sized 2) (rd (.comp (nth 1) (.comp .fst (.comp .fst (.comp .fst .fst)))) 11 h₀) fun _ _ x x' => by
              subst x; exact ⟨⟨x'.1 ▸ e.ok.taken h l, by change ((at' 5 e.w).get _).size ≤ 2; rw [x'.1, e.ok.taken h l]; exact Cost.Small.out _⟩, Nat.mul_le_mul_left 2 x'.2⟩)).test
            (by simp [Taken]))) (later P (by omega)) fun ok =>
        au_bind (S' := S) (au_each hN (fun _ => S) (fun _ => keep) (a₀ := fun _ => none) (r := table (maybe made)) (fun _ => get_zero _) fun _ i =>
          au_each hN (fun _ => S) (fun _ => keep) (a₀ := none) (r := maybe made) rfl fun _ j => (body a a' pe e ok.w i j).mono (n' := σ + κ + 7000000) keep (fun _ _ => id) keep (by
            rw [Nat.size_one, show Nat.size 5 = 3 by decide]; omega)) (later P (by omega)) fun out =>
        au_bind (S' := S) (r := any) (ac_write (a := PUnit.unit) (fun _ => rfl) trivial fun s z x => (write a a' pv e.w ok.w out s z x).le (by decide +kernel : _ ≤ 5000000)) (later P (by omega)) fun g =>
          (au_pure fun s z x => (reply _ out g.w z).le (by decide +kernel : _ ≤ 5000000)).mono keep (fun _ _ => id) (later P (by omega)) le_rfl
    have one := ac_from (tables.le (by decide +kernel : _ ≤ 30000)) fun _ ⟨a, a', e, pv, pe⟩ => e ▸ all a a' pv pe
    exact (ac_close one (later P le_rfl _ _ (begun hd ht))).mono (fun _ _ x => ⟨sized_le (by have := (wide_ge (F := F)).1; omega) x.1, x.2.1, x.2.2.1⟩) (by
      have a : F.N * (σ + κ + 7000000 + 200) + 1300 + 200 ≤ F.N * (σ + κ + 2 ^ 23) := by have := (few (F := F)).1; nlinarith
      have a := Nat.mul_le_mul_left F.N a
      rw [← Nat.mul_assoc F.N F.N (σ + κ + 2 ^ 23), ← pow_two] at a
      rw [if_pos (show isList (.list h vk' ek' : Step F) = true from rfl)]
      refine le_trans ?_ (Nat.add_le_add fee_ge a)
      generalize F.N * (F.N * (σ + κ + 7000000 + 200) + 1300 + 200) = Y
      rw [Nat.size_one]; omega)
  · exact Sized.out.trans (by norm_num [wd_eq, size_log]; omega)
end Cost.Flurry.Front
