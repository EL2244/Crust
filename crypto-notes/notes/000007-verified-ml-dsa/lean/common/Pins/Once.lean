import PinsWork
import Signer.Tables
import Signer.Lazy
import Signer.Land
import Pins.Problems
/-! The pins on one run, on the tables and on their polynomials. -/
namespace MlDsa.Pins.Run
open Skel Skel.Q Skel.Dist Classical Signer Signer.Once Quant
open Problems (Y Sb Rho Mat Sol unifT keyLaw tOf)
variable {Q A C α β : Type} {G : Reg XQ Y}

theorem some_supp {d : Skel.Dist α} (h : d.mass = 1) : ∃ x, d.Supp x := byContradiction fun n => by
  have := E_congr_supp (d := d) (f := fun _ => 1) (g := fun _ => 0) fun x s => (n ⟨x, s⟩).elim
  rw [E_zero] at this
  exact absurd (h.symm.trans this) (by decide)
theorem pad_mass : Orc.padLaw.mass = 1 := padLaw_eq ▸ prodF_mass _ (fun _ => Orc.iid_mass (Orc.octets_mass _) _) _
theorem setUp_mass {d : Skel.Dist Sb} (h : d.mass = 1) (M) : (setUp d M).mass = 1 :=
  Problems.PF.mass_bind h fun _ => Problems.PF.mass_bind Problems.PF.xaLaw_mass fun _ =>
    Problems.PF.mass_bind Problems.PF.unifT_mass fun _ => (Problems.PF.mass_map ..).trans pad_mass
theorem law_mass {d : Skel.Dist Sb} (h : d.mass = 1) : (law d).mass = 1 :=
  Problems.PF.mass_bind h fun _ => Problems.PF.mass_bind Problems.PF.xaLaw_mass fun _ => (Problems.PF.mass_map ..).trans pad_mass
theorem pure_mass (x : α) : (Dist.pure x).mass = 1 := E_pure ..
theorem key_supp : ∃ s, keyLaw.Supp s := some_supp Pins.mass_key
theorem rho_supp : ∃ ρ, (unifT Rho).Supp ρ := some_supp Problems.PF.unifT_mass
theorem sb_mass : (unifT Sb).mass = 1 := Problems.PF.unifT_mass

/-! One run -/
theorem free_zero (P : Prog Q A α) (n) : P.Budget (fun _ => 0) n := (Join.budget_zero P).mono (Nat.zero_le n)
theorem run_few (W : Once.Wrapper C) (x) {T : QP G C Ans Forgery} {n} (h : T.Budget (fun _ => 0) 1 n) : (run W x T).Budget (fun _ => 0) 1 n :=
  (QP.Budget.via _ (fun _ _ => free_zero _ _) (Sd.land_budget _ _ h) _).bind (m := 0) fun _ => .ofProg (free_zero _ _)
theorem run_many (W : Once.Wrapper C) (x f) (K : _ → QP (reg G) XQ Y α) {s n}
    (h : ((run W x (calls (.ret f) s : QP G ..)).bind K).Budget (fun _ => 0) 1 n) : s ≤ n := by
  induction s generalizing n with
  | zero => omega
  | succ s ih => have := (h ()).1; have := ih (h ()).2; omega
theorem singleRun : Claim.singleRun := by
  refine ⟨fun G W x => ⟨fun _ => rfl, fun c k => QP.bind_assoc .., fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩, ?_⟩
  intro X B W h G g M t sb few one
  refine ⟨fun A n b => ?_, fun f s n b => ?_⟩
  · simp only [few]
    rw [(h G A g).1]
    exact ⟨fun _ _ _ _ => (run_few _ _ b).map _, fun _ _ => (run_few _ _ b).bind (m := 0) fun _ => .ofProg (free_zero _ _),
      fun _ _ => (run_few _ _ b).map _⟩
  · simp only [one] at b
    rw [(h G _ g).1] at b
    obtain ⟨k, a⟩ := key_supp
    obtain ⟨x, c⟩ := some_supp (setUp_mass sb_mass M)
    obtain ⟨y, d⟩ := some_supp (setUp_mass (pure_mass sb) M)
    exact b.elim (fun b => run_many _ _ _ _ (b k a x c)) fun b => b.elim (fun b => run_many _ _ _ _ (b x c)) fun b => run_many _ _ _ _ (b y d)

/-! Reads of the tables -/
theorem asks_bind {R : Reg XQ Y} (l : List Q) (K : α → QP R Q A β) : (QP.ofProg (asks l)).bind K = .ofProg (asks l) := by
  induction l with
  | nil => exact congrArg (QP.coin _) (funext fun b => b.elim)
  | cons p l ih => exact congrArg (QP.ask p) (funext fun _ => ih)
theorem run_asking (ps x t) (T : QP G C Ans Forgery) (K : _ → QP (reg G) XQ Y α) : (run (asking ps x t) x T).bind K =
    ((land x.1 x.2.1 T).via (fun _ _ => .ret (.seen [], ())) (fun _ => []) ()).bind fun _ => .ofProg (asks (ps x)) :=
  (QP.bind_assoc ..).trans (congrArg _ (funext fun _ => asks_bind ..))
def head {R : Reg XQ Y} : QP R Q A α → Option Q
  | .ask q _ => some q
  | _ => none
theorem seen {J V : Type} [DecidableEq J] {R : Reg XQ Y} {k} {F : (J → V) → QP R Q A α} (h : Calls k F) (T : J → V) :
    ∃ l : List J, l.length ≤ k ∧ ∀ T', (∀ j ∈ l, T' j = T j) → head (F T') = head (F T) := by
  induction h generalizing T with
  | more _ l ih => exact (ih T).imp fun _ h => ⟨Nat.le_trans h.1 l, h.2⟩
  | read j _ ih =>
    obtain ⟨l, a, b⟩ := ih (T j) T
    have e : ∀ U : J → V, U j = T j → setAt U j (T j) = U := fun U u => funext fun z => by
      unfold setAt; split
      · next c => rw [c, u]
      · rfl
    refine ⟨j :: l, Nat.succ_le_succ a, fun T' m => ?_⟩
    have := b T' fun z hz => m z (.tail _ hz)
    simpa only [e T' (m j (.head _)), e T rfl] using this
  | _ => exact ⟨[], Nat.zero_le _, fun _ _ => by simp only [head]⟩
theorem peek_le {l : List Cnt.Key} (n : l.Nodup) {k} {R : Reg XQ Y}
    (h : Calls k fun T : Tables => (.ofProg (asks [firsts l T.sb]) : QP R XQ Y α)) : l.length ≤ k := by
  obtain ⟨u, a, b⟩ := seen h fun _ => default
  refine Nat.le_trans ?_ a
  rw [← List.length_map (Sum.inr : Cnt.Key → Rho ⊕ Cnt.Key)]
  refine List.Nodup.length_le_of_subset (List.Pairwise.map _ (fun _ _ h e => h (Sum.inr.inj e)) n) fun j m => byContradiction fun o => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 m
  have e := b (setAt (fun _ => default) (.inr c) (fun _ _ => 0, [], fun _ => 1)) fun z hz => setAt_ne _ _ fun e => o (e ▸ hz)
  have e := List.map_inj_left.1 (Prod.mk.inj (Prod.mk.inj (Option.some.inj e)).2).1 c hc
  simp only [Tables.sb, setAt_self] at e
  exact absurd e (by decide)
theorem peek_calls (l : List Cnt.Key) {R : Reg XQ Y} :
    Calls l.length fun T : Tables => (.ofProg (asks [firsts l T.sb]) : QP R XQ Y α) :=
  of_vp (P := fun sb => asks [firsts l sb]) (.loc l (fun sb sb' e => by
    unfold firsts; rw [List.map_congr_left fun c m => by rw [e c m]]) (Nat.le_refl _))
theorem peek_sparing (l : List Cnt.Key) {c : C → Nat} {T : QP G C Ans Forgery} {q k} (h : T.Budget c 1 q) (le : q + l.length ≤ k) :
    Sparing k (peek l) T := fun M t =>
  have a : ∀ {α : Type} ρ (K : Tables → _ → QP (reg G) XQ Y α), Calls k fun U : Tables =>
      (run (peek l (U.setting M ρ) t) (U.setting M ρ) T).bind (K U) := fun ρ K => by
    simp only [peek, run_asking]
    exact .more (land_calls M ρ h (I := fun _ => True) (f := fun _ _ _ => .ret (.seen [], ())) (fun _ _ _ => .ret _) (fun _ _ _ _ => trivial)
      (fin := fun U _ => .ofProg (asks [firsts l U.sb])) (fun _ => peek_calls l) trivial) le
  ⟨fun ρ => a ρ _, fun ρ => a ρ _, fun ρ => a ρ _⟩
theorem wise_less {J V : Type} {k m} {D D' : Skel.Dist (J → V)} (w : Wise m D D') (le : k ≤ m) : Wise k D D' :=
  fun l h => w l (Nat.le_trans h le)
theorem peek_budget (l : List Cnt.Key) (f M ρ t c) (T : Tables) (K : _ → QP (reg G) XQ Y α) :
    ((run (peek l (T.setting M ρ) t) (T.setting M ρ) (.ret f : QP G C ..)).bind K).Budget c 0 0 ↔ c (firsts l T.sb) = 0 :=
  ⟨fun h => Nat.le_zero.1 h.1, fun h => ⟨Nat.le_of_eq h, fun _ b => b.elim⟩⟩
attribute [local irreducible] law Dist.Supp in
theorem drawn_from (l : List Cnt.Key) (f) (L : Skel.Dist Sb → Skel.Dist Tables) (c M t sb) : let B := redOn L (peek l) (.ret f : QP G C ..)
    let free d := ∀ T, (L d).Supp T → c (firsts l T.sb) = 0
    ((B.short M).Budget c 0 0 ↔ free (unifT Sb)) ∧ ((B.dist M t).Budget c 0 0 ↔ free (unifT Sb)) ∧
      ((B.solve sb M t).Budget c 0 0 ↔ free (.pure sb)) := by
  obtain ⟨s, a⟩ := key_supp
  obtain ⟨ρ, b⟩ := rho_supp
  exact ⟨⟨fun h T m => (peek_budget ..).1 (h s a ρ b T m), fun h _ _ _ _ T m => (peek_budget ..).2 (h T m)⟩,
    ⟨fun h T m => (peek_budget ..).1 (h ρ b T m), fun h _ _ T m => (peek_budget ..).2 (h T m)⟩,
    ⟨fun h T m => (peek_budget ..).1 (h ρ b T m), fun h _ _ T m => (peek_budget ..).2 (h T m)⟩⟩
theorem tableReads : Claim.tableReads := by
  refine ⟨fun d M g => ?_, fun G k W A => ⟨fun h M t ρ => ⟨(h M t).1 ρ, (h M t).2.1 ρ, (h M t).2.2 ρ⟩,
    fun h M t => ⟨fun ρ => (h M t ρ).1, fun ρ => (h M t ρ).2.1, fun ρ => (h M t ρ).2.2⟩⟩, fun B W h G A g q k n c p a b d le => ?_,
    fun {X} l G f => ⟨fun n => ?_, drawn_from l f⟩⟩
  · rw [Hop.Hard.setUp_E]
    simp only [law, E_bind, E_map]
    rw [E_comm (unifT Rho)]
    refine E_congr _ fun sb => ?_
    rw [E_comm]
    rfl
  · have e := (h G A g).2 q k n p a b d
    exact ⟨fun M t => ⟨fun ρ => .more ((e.1 M t).1 ρ) le, fun ρ => .more ((e.1 M t).2.1 ρ) le, fun ρ => .more ((e.1 M t).2.2 ρ) le⟩,
      fun L w => e.2 L fun d => wise_less (w d) (by omega)⟩
  · have e : ∀ k, Sparing k (peek l) (.ret f : QP G (Cmd × X) Ans Forgery) → l.length ≤ k := fun k h => by
      have := (h (fun _ _ => 0) []).2.1 ⟨0, by decide⟩
      simp only [peek, QP.map, run_asking] at this
      exact peek_le n this
    refine ⟨fun k => ⟨e k, fun le => peek_sparing l (c := fun _ => 0) (q := 0) trivial (by omega)⟩,
      fun h => e _ ((h G (.ret f) 0).2 0 0 0 trivial trivial trivial trivial).1,
      fun le => is_of fun G A g => ⟨rfl, fun q k n _ a _ _ => peek_sparing l a (by unfold all at *; omega)⟩⟩

/-! Polynomials -/
theorem asks_budget [Nonempty A] (l : List Q) (n) : (asks l : Prog Q A α).Budget (fun _ => 1) n ↔ l.length ≤ n := by
  induction l generalizing n with
  | nil => exact ⟨fun _ => Nat.zero_le _, fun _ b => b.elim⟩
  | cons p l ih =>
    exact ⟨fun h => by have : 1 ≤ n := h.1; have := (ih (n - 1)).1 (h.2 (choice ‹_›)); simp only [List.length_cons]; omega,
      fun h => by simp only [List.length_cons] at h; exact ⟨show 1 ≤ n by omega, fun _ => (ih (n - 1)).2 (by omega)⟩⟩
theorem polys_mass (k) {d : Skel.Dist Sb} (h : d.mass = 1) : (polys k d).mass = 1 := (polys_wise k d [] (Nat.zero_le _)).symm.trans (law_mass h)
theorem family_supp {K J V n k name φ} {f : J → V} (h : (family K n k name φ).Supp f) : ∃ cs : List (rise K n).T, cs.length = k ∧
    ∀ j, f j = φ (coords K n (FinSum.peval cs (pack K n (name j)))) :=
  have ⟨cs, a, b⟩ := supp_map h
  ⟨cs, (Orc.iid_supp a).1, fun _ => b ▸ rfl⟩
theorem unif_supp [FinSum.FinT α] (x : α) : (unifT α).Supp x := ⟨_, List.mem_map.2 ⟨x, FinSum.mem_univ x, rfl⟩,
  Rat.inv_pos.2 (Rat.natCast_pos.2 (List.length_pos_of_mem (FinSum.mem_univ x)))⟩
theorem pure_ne (sb : Sb) : Dist.pure sb ≠ unifT Sb := fun e => by
  have a : ∀ x, x = sb := fun x => supp_pure (by rw [e]; exact unif_supp x)
  have b := (a fun _ _ => 0).trans (a fun _ _ => 1).symm
  have c : (0 : Fin 256) = 1 := congrFun (congrFun b fun _ => 0) 0
  exact absurd c (by decide)
theorem bounded (l : List Nat) : ∃ n, ∀ m ∈ l, m < n := by
  induction l with
  | nil => exact ⟨0, nofun⟩
  | cons a l ih =>
    obtain ⟨n, h⟩ := ih
    exact ⟨a + n + 1, fun m e => (List.mem_cons.1 e).elim (fun _ => by omega) fun e => by have := h m e; omega⟩
theorem polynomialTables : Claim.polynomialTables := by
  refine ⟨fun B W h G A g q k n p a b d => ?_, fun ps => ⟨fun h => ?_, fun le G A g q k n p a b d => ?_⟩, polys_wise, fun k sb T h => ?_,
    fun l i => Fin.ofNat 256 (l.getD i.val 0), fun l => Problems.matOf ((l.take (entries * 256)).getD · 0), pieces 1024 entries, fun k T h => ?_⟩
  · obtain ⟨u, ⟨zs, r⟩, e⟩ := h G A g q k n p a b d
    obtain ⟨l, y⟩ := bounded (zs.map fun p => grade (Signer.number p))
    exact ⟨fun M t sb => ⟨(u M).1, ((u M).2 t).1, ((u M).2 t).2 sb⟩, l, fun l' le => e zs l' r fun p m =>
      Nat.lt_of_lt_of_le (y _ (List.mem_map.2 ⟨p, m, rfl⟩)) le⟩
  · obtain ⟨ρ, r⟩ := rho_supp
    obtain ⟨T, m⟩ := some_supp (polys_mass (2 * all 0 0 0) sb_mass)
    have := (((h Join.unit (.ret (0, [], [])) 0 0 0 0 trivial trivial trivial trivial).1 fun _ _ => 0).2 []).1 ρ r T m
    simp only [run_asking] at this
    exact (asks_budget ..).1 (Join.of_ofProg this)
  · intro z B'
    have y : ∀ {α : Type} x t (K : _ → QP (reg G) XQ Y α), ((run (asking (fun _ => ps) x t) x A).bind K).Budget (fun _ => 1) 1 z := fun x t K => by
      rw [run_asking]
      exact ((QP.Budget.via (c' := fun _ => 1) (impl := fun _ _ => .ret (.seen [], ())) _ (fun _ _ => trivial) (Sd.land_budget _ _ a) _).bind fun _ =>
        .ofProg ((asks_budget (A := Y) ..).2 le)).mono (show q + all 0 0 0 ≤ all q k n by unfold all; omega)
    have u : ∀ M, (B'.short M).Budget (fun _ => 1) 1 z ∧ ∀ t, (B'.dist M t).Budget (fun _ => 1) 1 z ∧
        ∀ sb, (B'.solve sb M t).Budget (fun _ => 1) 1 z := fun M => ⟨fun _ _ _ _ _ _ => y .., fun t => ⟨fun _ _ _ _ => y .., fun _ _ _ _ _ => y ..⟩⟩
    have s : Sparing z (asking fun _ => ps) A := fun M t =>
      have v : ∀ {α : Type} ρ (K : Tables → _ → QP (reg G) XQ Y α), Calls z fun U : Tables =>
          (run (asking (fun _ => ps) (U.setting M ρ) t) (U.setting M ρ) A).bind (K U) := fun ρ K => by
        simp only [run_asking]
        exact .more (land_calls M ρ a (I := fun _ => True) (f := fun _ _ _ => .ret (.seen [], ())) (fun _ _ _ => .ret _) (fun _ _ _ _ => trivial)
          (fin := fun _ _ => .ofProg (asks ps)) (k := 0) (fun _ => .const _) trivial) (show q + 0 ≤ all q k n by unfold all; omega)
      ⟨fun ρ => v ρ _, fun ρ => v ρ _, fun ρ => v ρ _⟩
    refine ⟨u, Poly.reach B', fun zs l r lt st => ?_⟩
    obtain ⟨x, y, w⟩ := Poly.same B' Poly.number_inj r lt u
    rw [← on_adv s (polys_wise _) st]
    unfold Red.adv; rw [x, y, w]
  · unfold Once.polys at h
    rw [if_neg (pure_ne sb)] at h
    obtain ⟨_, a, h⟩ := supp_bind h
    obtain ⟨_, _, h⟩ := supp_bind h
    obtain ⟨_, _, rfl⟩ := supp_map h
    exact supp_pure a
  · unfold Once.polys at h
    rw [if_pos rfl] at h
    obtain ⟨_, a, h⟩ := supp_bind h
    obtain ⟨_, b, h⟩ := supp_bind h
    obtain ⟨_, c, rfl⟩ := supp_map h
    exact ⟨family_supp a, family_supp b, family_supp c⟩

/-! Entries drawn at first use -/
theorem asks_then {γ : Type} (l : List Q) (K : α → Prog Q A γ) : (asks l).bind K = asks l := by
  induction l with
  | nil => exact congrArg (Prog.coin _) (funext fun b => b.elim)
  | cons p l ih => exact congrArg (Prog.ask p) (funext fun _ => ih)
section
open Lazy
variable {X : Type} (K : Kind X) (M : Mat) (k : Problems.Key) (U : _ → Rd Low LowAns α) (V : _ → Rd XQ Y β)
theorem read_nil (p : XQ) : Book.read [] p = .ask p .ret := rfl
theorem reads_le (ps : List XQ) (h : ∀ p ∈ ps, held p = true) (n)
    (b : ((((((asks (ps.map .xof) : Adv).via (Lazy.wrap K M k) {}).bind U).via (serve M k) []).bind V).Budget Reads.isRead n)) : ps.length ≤ n := by
  induction ps generalizing n with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    simp only [List.map_cons, asks, Prog.via, Lazy.wrap, h p (.head _), if_true] at b
    have a : 1 ≤ n := b.1
    have c := b.2 (.inr blank)
    have : l.length ≤ n - 1 := ih (fun q m => h q (.tail _ m)) _ (by
      cases e : Orc.known (env M k blank) (fun _ => blank.2.1) p with
      | none => simp only [Prog.bind, Prog.map, Prog.via, e, Option.elim, askH, Reads.up, serve, read_nil] at c; exact c.2 (.inl fun _ => 0)
      | some y => simp only [Prog.bind, Prog.map, Prog.via, e] at c; exact c)
    simp only [List.length_cons]; omega
theorem calls_le (sb) (ps : List XQ) (h : ∀ p ∈ ps, held p = false) (n)
    (b : (Reads.drawn (Lazy.law sb) (((((asks (ps.map .xof) : Adv).via (Lazy.wrap K M k) {}).bind U).via (serve M k) []).bind V)).Budget (fun _ => 1) n) :
    ps.length ≤ n := by
  induction ps generalizing n with
  | nil => exact Nat.zero_le _
  | cons p l ih =>
    simp only [List.map_cons, asks, Prog.via, Lazy.wrap, h p (.head _), Bool.false_eq_true, if_false, Prog.bind, Prog.map, Option.elim, askH, Reads.up,
      serve, read_nil] at b
    have a : 1 ≤ n := b.1
    have : l.length ≤ n - 1 := ih (fun q m => h q (.tail _ m)) _ (b.2 fun _ => 0)
    simp only [List.length_cons]; omega
theorem mute {X : Type} (A : Prog (Cmd × X) Ans Forgery) (g : Nat) : let P := Lazy.down (Lazy.asking []) A g
    (∀ (f f' : Top → Cmd → Prog Low LowAns (Ans × Top)) t, P.via f t = P.via f' t) ∧ ∀ c n, P.Budget c n := by
  induction A with
  | ret x => exact ⟨fun _ _ _ => rfl, fun _ _ => trivial⟩
  | ask q k _ => exact ⟨fun _ _ _ => congrArg (Prog.coin _) (funext fun b => b.elim), fun _ _ b => b.elim⟩
  | coin d k ih => exact ⟨fun f f' t => congrArg (Prog.coin d) (funext fun b => (ih b).1 f f' t), fun c n b _ => (ih b).2 c n⟩
open Join Lazy Reads in
theorem drawn_mute {X : Type} : ∃ R, Drawn (X := X) (Lazy.asking []) R := by
  let S (A g) := Signer.simulate (down (X := X) (Lazy.asking []) A g)
  refine ⟨fun A g => {
      dist M t := (Prog.coin (setUp (unifT Sb) M) fun x => (S A g x t).bind (Signer.free x.1 M t)).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩
      solve sb M t := ((Prog.coin (setUp (.pure sb) M) fun x => (S A g x t).map (·.1)).via (spare inH) []).map (·.1)
      short M := (Prog.coin keyLaw fun s => .coin (setUp (unifT Sb) M) fun x =>
        (S A g x (tOf M s)).map (Signer.gap x.1 M (tOf M s))).out ⟨_, .pure [], lazy (FinSum.univ Y)⟩ },
    drawn_of (Lazy.asking []) (fun _ _ => ⟨fun (b : Empty) => b.elim, fun _ => Cover.rets_fail _⟩) Signer.simulate _
    (fun A g M k e => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) (fun P q n x t a b => ?_)
    fun A g q m n _ _ _ => ⟨0, by unfold all; omega, (mute A g).2 _ _, (mute A g).2 _ _⟩⟩
  · rw [simulate_eq, fix_serve, fix_bind, fix_via, (mute A g).1 _ (Signer.wrap (envOf M k e) (padOf e) k)]
    simp only [fix_claimed, Signer.simulate, xa_envOf]
  · have z := Hop.Hard.simulate_budget (A := (QP.ofProg P : AdvQ unit)) (.ofProg a) (.ofProg b) x t
    rw [simulate_ofProg] at z
    exact of_ofProg z
attribute [local irreducible] all in
theorem drawnTables : Claim.drawnTables := by
  intro X
  refine ⟨fun K R h A g => ⟨?_, ?_, ?_, fun q m n a b c M k sb => ?_⟩, drawn_mute, fun x ps b R e h => ?_⟩
  · have d : ∀ M t G, ((R A g).dist M t).E G = ((Lazy.red K A g).dist M t).E G := fun M t => ((h A g M).1.2 t).1
    simp only [Problems.advMLWE, Dist.Pr, d]
  · have y : ∀ sb M t (f : Sol → Prog Bytes Y Bool) G, ((((R A g).solve sb M t).bind f).out Problems.sysH).E G =
        ((((Lazy.red K A g).solve sb M t).bind f).out Problems.sysH).E G := fun sb M t f => Prog.Alike.out (fun _ st s G => by
      rw [Prog.E_run_bind, Prog.E_run_bind]; exact ((h A g M).1.2 t).2 sb _ st s _) _
    simp only [Problems.succSTM, Dist.Pr, y]
  · have u : ∀ M G, ((R A g).short M).E G = ((Lazy.red K A g).short M).E G := fun M => (h A g M).1.1
    simp only [succMSIS, Dist.Pr, u]
  · have z := (h A g M).2 q m n a b c k
    exact ⟨⟨z.1.1, z.1.2 sb⟩, ⟨z.2.1.1, z.2.1.2 sb⟩, z.2.2.1, z.2.2.2 sb⟩
  · have z := ((h (.ask (.expose 0, x) fun _ => .ret (0, [], [])) 0 fun _ _ => 0).2 0 0 0 ⟨Nat.le_refl 0, fun _ => trivial⟩
      ⟨Nat.le_refl 0, fun _ => trivial⟩ ⟨Nat.le_refl 0, fun _ => trivial⟩ ⟨⟨0, by decide⟩, []⟩).1
    have d : down (Lazy.asking ps) (.ask (.expose 0, x) fun _ => .ret (0, [], [])) 0 = asks (ps.map .xof) :=
      (congrArg (Prog.bind · _) (asks_then ..)).trans (asks_then ..)
    unfold decides at z
    rw [simulate_eq, d] at z
    cases b
    · exact calls_le _ _ _ _ _ (fun _ => .zero) ps e _ (z.2 _)
    · exact reads_le _ _ _ _ _ ps e _ z.1
end
end MlDsa.Pins.Run
