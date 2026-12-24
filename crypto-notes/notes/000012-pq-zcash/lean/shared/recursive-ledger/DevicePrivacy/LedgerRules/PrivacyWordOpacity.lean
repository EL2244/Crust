import DevicePrivacy.LedgerRules.PrivacyTableFacts
import DevicePrivacy.MirrorNamespace
mirror
open DevicePrivacy
/-! Shapes of named words; secrets; opacity. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false
namespace DevicePrivacy.LedgerRules.Criterion
open LedgerRules.ChainCircuits
variable {P : Par} {two : Bool} {R : Nat} {accts : List Acct} {roles : List Role} {p : KP P two R accts roles}
theorem hT_inj {g g' xs ys} : hT g xs = hT g' ys ↔ g = g' ∧ xs = ys :=
  ⟨fun e => by injection e with a b; exact ⟨a, list_inj b⟩, fun ⟨a, b⟩ => a ▸ b ▸ rfl⟩
def nU (v : U) : Term := .num (limbs v 0 0 0 : Nat)
theorem nU_inj {v w : U} : nU v = nU w ↔ v = w := by simp [nU, limbs, Int.natCast_inj, UInt64.toNat_inj]
theorem nT_eq {i j} (a : i < 2 ^ 64) (b : j < 2 ^ 64) (e : nT i = nT j) : i = j := by
  have := congrArg UInt64.toNat (nU_inj.1 e); simp only [UInt64.toNat_ofNat'] at this; omega
def vrT (q : Nat) : Term := hT DomainTagNumber.key [.seed q, .num 4, .num 0]
def kyT (q r j : Nat) : Term := hT DomainTagNumber.key [vrT q, .num r, .num j]
def oT (q j : Nat) : Term := hT DomainTagNumber.ow [hT 0 [hT DomainTagNumber.key [.seed q]], kyT q 1 j]
def pkT (a : Acct) : Term := hT DomainTagNumber.pk [oT a.1 a.2, hT DomainTagNumber.nk [kyT a.1 2 a.2]]
theorem pkT_inj {a b} (e : pkT a = pkT b) : a = b := by
  simp only [pkT, oT, kyT, vrT, hT_inj, List.cons.injEq, Term.seed.injEq, Term.num.injEq, Int.natCast_inj] at e
  exact Prod.ext (by grind) (by grind)
theorem cm_eq (n : Note Term) : n.cm (symOps p.lt) = hT DomainTagNumber.cm [hT DomainTagNumber.k [n.rcm, n.pk], n.psi, nU n.v] := rfl
theorem cm_inj {n m : Note Term} (e : n.cm (symOps p.lt) = m.cm (symOps p.lt)) : n = m := by
  cases n; cases m; simp only [cm_eq, hT_inj, List.cons.injEq, nU_inj] at e; simp; grind
theorem pk_eq (hP : P.Ok) (a) : pkOf (designQ P two R Term (symOps p.lt)) (env p) a = pkT a := by
  show hT DomainTagNumber.pk [u _ P _ _, _] = _
  rw [u, hP.on]; rfl
theorem nf_eq (hP : P.Ok) (q j n e) : nfT p q j n e = hT DomainTagNumber.nf [hT DomainTagNumber.mk [kyT q 2 j, oT q j, n.rcm, n.psi], nU 0, nT e] := by
  simp only [nfT, nfOf, PK.mkk, mkOf, u, uN, hP.on]; rfl
theorem Shut.same {r q pl q' pl'} (a : Shut p r q pl) (b : Shut p r q' pl') : q = q' ∧ pl = pl' := by
  obtain ⟨x, e, _, rfl, rfl⟩ := a; obtain ⟨y, e', _, rfl, rfl⟩ := b; cases e.symm.trans e'; exact ⟨rfl, rfl⟩
theorem OutAt.same {r t n m} (a : OutAt p r t n) (b : OutAt p r t m) : n = m := by
  obtain ⟨_, _, _, _, s, e, _, rfl⟩ := a; obtain ⟨_, _, _, _, s', e', _, rfl⟩ := b
  obtain ⟨_, rfl⟩ := s.same s'; cases e.symm.trans e'; rfl
theorem ChgOf.same {r n m} (a : ChgOf p r n) (b : ChgOf p r m) : n = m := by
  obtain ⟨_, _, s, e⟩ := a; obtain ⟨_, _, s', e'⟩ := b
  obtain ⟨_, rfl⟩ := s.same s'; exact Option.some.inj (e.symm.trans e')
theorem Born.eq {k r r'} (a : Born p k r) (b : Born p k r') : r = r' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e⟩ := a; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e'⟩ := b
  cases e.symm.trans e'; rfl
def CK (k : Nat) (ck : Term) : Prop := ∃ a vw, ck = hT DomainTagNumber.ck [a, .coin (3 * (k + 1)) 0, vw]
theorem CK.eq {k k' ck} (a : CK k ck) (b : CK k' ck) : k = k' := by
  obtain ⟨_, _, rfl⟩ := a; obtain ⟨_, _, e⟩ := b
  simp only [hT_inj, List.cons.injEq, Term.coin.injEq] at e; omega
theorem Shape.ck {r q pl k ck dg rho nin ord} (s : Shape p r q pl k ck dg rho nin ord) : Born p k r ∧ CK k ck :=
  ⟨let ⟨_, _, _, _, _, _, _, _, _, e, _⟩ := s.born; ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, e⟩, let ⟨_, e⟩ := s.key; ⟨_, _, e⟩⟩
theorem Shape.nodup {r q pl k ck dg rho nin ord} (s : Shape p r q pl k ck dg rho nin ord) {t t' i : Nat}
    (a : ord[t]? = some i) (b : ord[t']? = some i) : t = t' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, I⟩ := s.born
  exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 a).1 (I.perm.1.nodup_iff.2 List.nodup_range)).1 (a.trans b.symm)
/-- the request index behind a place on the wire -/
theorem Shape.idx {r q pl k ck dg rho nin ord} (s : Shape p r q pl k ck dg rho nin ord) {t : Nat} {a j} (e : (wired pl)[t]? = some (a, j)) :
    ∃ i, i < 2 ^ 16 ∧ ord[t]? = some i ∧ (a.sp = true ↔ i < nin) := by
  obtain ⟨_, ins, outs, _, _, _, _, _, _, _, rfl, I⟩ := s.born
  have l : t < ord.length := I.perm.2.1 ▸ (List.getElem?_eq_some_iff.1 e).1
  have m := List.mem_range.1 (I.perm.1.subset (List.getElem_mem l))
  have := I.perm.1.length_eq; have := s.small.1; rw [List.length_range] at *
  refine ⟨ord[t], by omega, List.getElem?_eq_getElem l, fun h => Nat.lt_of_not_le fun c => ?_, fun c => (I.sp t _ a j (List.getElem?_eq_getElem l) e c).1⟩
  obtain ⟨i, c⟩ := Nat.exists_eq_add_of_le c
  rw [(I.out t i a j (c ▸ List.getElem?_eq_getElem l) e).1] at h; cases h
variable (S : Shapes p)
include S
theorem out_shape {r t n} (h : OutAt p r t n) : ∃ q pl k ck dg rho nin ord i, Shut p r q pl ∧ Shape p r q pl k ck dg rho nin ord ∧ i < 2 ^ 16 ∧
    ord[t]? = some (nin + i) ∧ n.psi = hT DomainTagNumber.pad [rho, hT DomainTagNumber.co [ck, nT (4 * i + 2)]] ∧ n.rcm = hT DomainTagNumber.rcm [.coin (3 * (k + 1)) (2 * i + 1), n.psi] := by
  obtain ⟨q, pl, a, j, s, e, f, rfl⟩ := h
  obtain ⟨k, ck, dg, rho, nin, ord, sh⟩ := S r q pl s
  obtain ⟨i, l, o, c⟩ := sh.idx e
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt fun x => by rw [c.2 x] at f; cases f)
  exact ⟨q, pl, k, ck, dg, rho, nin, ord, i, s, sh, by omega, o, sh.out t i a j o e⟩
theorem psi_inj {r t n r' t' n'} (a : OutAt p r t n) (b : OutAt p r' t' n') (e : n.psi = n'.psi) : r = r' ∧ t = t' := by
  obtain ⟨q, pl, k, ck, dg, rho, nin, ord, i, s, sh, l, o, x, _⟩ := out_shape S a
  obtain ⟨_, _, k', ck', _, _, _, _, _, _, sh', _, _, y, _⟩ := out_shape S b
  have c : ck = ck' := by rw [x, y] at e; simp only [hT_inj, List.cons.injEq] at e; grind
  obtain rfl := sh.ck.1.eq (sh'.ck.2.eq (c ▸ sh.ck.2) ▸ sh'.ck.1)
  obtain ⟨_, _, a, j, s', w, f, rfl⟩ := b
  obtain ⟨rfl, rfl⟩ := s.same s'
  obtain ⟨i', l', o', c⟩ := sh.idx w
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt fun x => by rw [c.2 x] at f; cases f)
  rw [x, (sh.out t' i' a j o' w).1] at e
  simp only [hT_inj, List.cons.injEq, true_and, and_true] at e
  have := nT_eq (by omega) (by omega) e
  exact ⟨rfl, sh.nodup o (by rw [o']; congr 1; omega)⟩
theorem a_shape {r j a} (h : Val p (.A r j) a) : ∃ k ck dg rg os rest, Born p k r ∧ CK k ck ∧ j < 2 ^ 16 ∧
    a = hT DomainTagNumber.A [hT DomainTagNumber.rk (hT DomainTagNumber.al [hT DomainTagNumber.co [ck, dg, nT (8 * j + 5)], rg] :: os), rest] := by
  cases h with | A s e =>
  obtain ⟨k, ck, dg, rho, nin, ord, sh⟩ := S _ _ _ s
  obtain ⟨rg, os, rest, x⟩ := sh.A j a e
  have := (List.getElem?_eq_some_iff.1 e).1; have := sh.small
  exact ⟨k, ck, dg, rg, os, rest, sh.ck.1, sh.ck.2, by omega, x⟩
theorem a_inj {r j r' j' a} (x : Val p (.A r j) a) (y : Val p (.A r' j') a) : r = r' ∧ j = j' := by
  obtain ⟨k, ck, _, _, _, _, b, c, l, rfl⟩ := a_shape S x
  obtain ⟨k', ck', _, _, _, _, b', c', l', e⟩ := a_shape S y
  simp only [hT_inj, List.cons.injEq, true_and, and_true] at e
  have := nT_eq (by omega) (by omega) e.1.1.1.2.2
  exact ⟨b.eq (c'.eq (e.1.1.1.1 ▸ c) ▸ b'), by omega⟩
theorem chg_shape {r n} (h : ChgOf p r n) : (∃ j, Val p (.A r j) n.psi) ∧ ∃ k ck dg, Born p k r ∧ CK k ck ∧ n.rcm = hT DomainTagNumber.co [ck, dg, nT 0] := by
  obtain ⟨q, pl, s, e⟩ := h
  obtain ⟨k, ck, dg, rho, nin, ord, sh⟩ := S _ _ _ s
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, I⟩ := sh.born
  obtain ⟨m, e', _, _, g⟩ := I.chg
  cases e.symm.trans e'
  exact ⟨⟨_, .A s (List.getLast?_eq_getElem? ▸ g)⟩, k, ck, dg, sh.ck.1, sh.ck.2, sh.chg _ e⟩
theorem rcmF_inj {r n r' n'} (a : ChgOf p r n) (b : ChgOf p r' n') (e : n.rcm = n'.rcm) : r = r' := by
  obtain ⟨_, k, ck, _, x, c, u⟩ := chg_shape S a; obtain ⟨_, k', ck', _, x', c', v⟩ := chg_shape S b
  rw [u, v] at e; simp only [hT_inj, List.cons.injEq] at e
  exact x.eq (c'.eq (e.2.1 ▸ c) ▸ x')
theorem rcm_inj {r t n r' t' n'} (a : OutAt p r t n) (b : OutAt p r' t' n') (e : n.rcm = n'.rcm) : r = r' ∧ t = t' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ := out_shape S a
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, y⟩ := out_shape S b
  rw [x, y] at e; simp only [hT_inj, List.cons.injEq] at e
  exact psi_inj S a b e.2.2.1
theorem out_ne_chg {r t n r' n'} (a : OutAt p r t n) (b : ChgOf p r' n') : n.psi ≠ n'.psi := fun e => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x, _⟩ := out_shape S a
  obtain ⟨⟨_, y⟩, _⟩ := chg_shape S b
  obtain ⟨_, _, _, _, _, _, _, _, _, y⟩ := a_shape S y
  rw [x, y] at e; exact absurd (hT_inj.1 e).1 (by decide)
omit S
def tg : Term → Nat | .h g _ => g | .coin .. => 1000 | _ => 2000
def N.cls : N → Nat
  | .A .. => DomainTagNumber.A | .nf .. => DomainTagNumber.nf | .cm .. | .cmF .. => DomainTagNumber.cm | .pad .. => DomainTagNumber.pad | .rcm .. => DomainTagNumber.rcm | .rcmF _ => DomainTagNumber.co
  | .memo .. | .rel _ | .pw _ => 1000 | .pk _ => DomainTagNumber.pk
macro "tagne " g:ident : tactic => `(tactic| (exfalso; simp only [tg, N.cls] at $g:ident; revert $g:ident; decide))
include S
theorem val_tg {ν a} (h : Val p ν a) : tg a = ν.cls := by
  cases h with
  | A s e => obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := a_shape S (.A s e); rfl
  | pad o => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x, _⟩ := out_shape S o; rw [x]; rfl
  | rcm o => obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, x⟩ := out_shape S o; rw [x]; rfl
  | rcmF o => obtain ⟨_, _, _, _, _, _, x⟩ := chg_shape S o; rw [x]; rfl
  | _ => rfl
variable {h : Nat}
theorem not_val {a} (t : tg a ∉ [DomainTagNumber.A, DomainTagNumber.nf, DomainTagNumber.cm, DomainTagNumber.pad, DomainTagNumber.rcm, DomainTagNumber.co, 1000, DomainTagNumber.pk]) : ¬ Vals p h a := fun ⟨ν, _, v⟩ =>
  t (by rw [val_tg S v]; cases ν <;> simp [N.cls])
omit S in
theorem opq_h {V g xs x} (m : x ∈ xs) (s : ¬ Der V x) : Opaque V (hT g xs) := ⟨x, by rwa [args_list], s⟩
theorem sec_in {g xs x} (s : ¬ Der (Vals p h) x) (m : x ∈ xs := by simp) (t : g ∉ [DomainTagNumber.A, DomainTagNumber.nf, DomainTagNumber.cm, DomainTagNumber.pad, DomainTagNumber.rcm, DomainTagNumber.co, 1000, DomainTagNumber.pk] := by decide) :
    ¬ Der (Vals p h) (hT g xs) := (opq_h m s).secret (not_val S t)
theorem sec_ky (q r j) : ¬ Der (Vals p h) (kyT q r j) :=
  sec_in S (x := vrT q) (sec_in S (x := .seed q) fun d => not_val S (a := .seed q) (by simp only [tg]; decide) d.seed)
theorem sec_coin {t i} (b : i = 0 ∨ ∃ r, Born p t r) : ¬ Der (Vals p h) (.coin (3 * (t + 1)) i) := fun d => by
  obtain ⟨ν, s, v⟩ := d.coin
  have g := val_tg S v
  generalize e : Term.coin (3 * (t + 1)) i = a at v
  cases v
  case pw =>
    obtain ⟨k, rfl, _, _, _, _, _, _, _, _, _, _, x⟩ := s
    injection e with e1 e2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, y⟩ := b.resolve_left (by omega)
    obtain rfl : t = k := by omega
    cases x.symm.trans y
  all_goals first | tagne g | (injection e; omega)
theorem sec_ck {k ck} (c : CK k ck) : ¬ Der (Vals p h) ck := by obtain ⟨_, _, rfl⟩ := c; exact sec_in S (sec_coin S (.inl rfl)) (.tail _ (.head _))
theorem co_val {xs} (v : Vals p h (hT DomainTagNumber.co xs)) : ∃ r n, Shown p h (.rcmF r) ∧ ChgOf p r n ∧ n.rcm = hT DomainTagNumber.co xs := by
  obtain ⟨ν, s, v⟩ := v
  have g := val_tg S v
  generalize e : hT DomainTagNumber.co xs = a at v
  cases v <;> first | tagne g | exact ⟨_, _, s, ‹_›, rfl⟩
theorem rcm_val {xs} (v : Vals p h (hT DomainTagNumber.rcm xs)) : ∃ r t n, Shown p h (.rcm r t) ∧ OutAt p r t n ∧ n.rcm = hT DomainTagNumber.rcm xs := by
  obtain ⟨ν, s, v⟩ := v
  have g := val_tg S v
  generalize e : hT DomainTagNumber.rcm xs = a at v
  cases v <;> first | tagne g | exact ⟨_, _, _, s, ‹_›, rfl⟩
theorem sec_co {k ck l} (c : CK k ck) (n : ∀ d, l ≠ [d, nT 0]) : ¬ Der (Vals p h) (hT DomainTagNumber.co (ck :: l)) :=
  (opq_h (.head _) (sec_ck S c)).secret fun v => by
    obtain ⟨_, _, _, o, e⟩ := co_val S v
    obtain ⟨_, _, _, _, _, _, x⟩ := chg_shape S o
    rw [x] at e; exact n _ (List.cons.inj (hT_inj.1 e).2).2.symm
theorem rcm_shown {r t n} (o : OutAt p r t n) (d : Der (Vals p h) n.rcm) : Shown p h (.rcm r t) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, sh, _, _, _, x⟩ := out_shape S o
  refine Classical.byContradiction fun c => ((x ▸ opq_h (.head _) (sec_coin S (.inr ⟨_, sh.ck.1⟩)) : Opaque _ n.rcm).secret fun v => c ?_) d
  obtain ⟨_, _, _, s, o', e⟩ := rcm_val S (x ▸ v)
  obtain ⟨rfl, rfl⟩ := rcm_inj S o o' (x.trans e.symm); exact s
theorem rcmF_shown {r n} (o : ChgOf p r n) (d : Der (Vals p h) n.rcm) : Shown p h (.rcmF r) := by
  obtain ⟨_, _, _, _, _, c', x⟩ := chg_shape S o
  refine Classical.byContradiction fun c => ((x ▸ opq_h (.head _) (sec_ck S c') : Opaque _ n.rcm).secret fun v => c ?_) d
  obtain ⟨_, _, s, o', e⟩ := co_val S (x ▸ v)
  obtain rfl := rcmF_inj S o o' (x.trans e.symm); exact s
theorem opq_K (hP : P.Ok) {ν a} (v : Val p ν a) (c : ∀ r t, ν = .cm r t → ¬ Shown p h (.rcm r t)) (f : ∀ r f, ν = .cmF r f → ¬ Shown p h (.rcmF r)) :
    Opaque (Vals p h) a := by
  cases v with
  | A s e =>
    obtain ⟨_, _, _, _, _, _, _, k, l, rfl⟩ := a_shape S (.A s e)
    refine opq_h (.head _) (sec_in S (sec_in S (sec_co S k fun d e => ?_) (.head _)) (.head _))
    have := nT_eq (by omega) (by omega) (List.cons.inj (List.cons.inj e).2).1; omega
  | nf => rw [nf_eq hP]; exact opq_h (.head _) (sec_in S (sec_ky S _ _ _) (.head _))
  | cm o => exact opq_h (.head _) (sec_in S (fun d => c _ _ rfl (rcm_shown S o d)) (.head _))
  | cmF _ o => exact opq_h (.head _) (sec_in S (fun d => f _ _ rfl (rcmF_shown S o d)) (.head _))
  | pad o =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, sh, _, _, x, _⟩ := out_shape S o
    rw [x]; exact opq_h (.tail _ (.head _)) (sec_co S sh.ck.2 nofun)
  | rcm o => obtain ⟨_, _, _, _, _, _, _, _, _, _, sh, _, _, _, x⟩ := out_shape S o; rw [x]; exact opq_h (.head _) (sec_coin S (.inr ⟨_, sh.ck.1⟩))
  | rcmF o => obtain ⟨_, _, _, _, _, k, x⟩ := chg_shape S o; rw [x]; exact opq_h (.head _) (sec_ck S k)
  | memo | rel | pw => trivial
  | pk => rw [pk_eq hP]; exact opq_h (.tail _ (.head _)) (sec_in S (sec_ky S _ _ _) (.head _))
theorem seen_K (hP : P.Ok) {ν a} (v : Val p ν a) (d : Der (Vals p h) a) (k : (∃ r j, ν = .A r j) ∨ ∃ b, ν = .pk b) : Shown p h ν := by
  refine Classical.byContradiction fun c => (opq_K S hP v ?_ ?_).secret (fun ⟨μ, s, w⟩ => c ?_) d
  · rcases k with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact nofun
  · rcases k with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> exact nofun
  have g := (val_tg S v).symm.trans (val_tg S w)
  rcases k with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> cases μ <;> first | tagne g | skip
  · exact (a_inj S v w).1 ▸ s
  · cases v; generalize e : pkOf _ _ _ = a at w; cases w
    rw [pk_eq hP, pk_eq hP] at e; exact pkT_inj e ▸ s
end DevicePrivacy.LedgerRules.Criterion
