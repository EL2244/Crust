import AccountVoids.LiteralVoidKey
import AccountVoids.VoidTerms
import LedgerRules.QuadHistorySlot
/-! Literal voids, terms: the one-to-one map f = (names to keys) after (0 and its name change places). -/
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
namespace LedgerRules.LiteralVoids
open LedgerRules.ChainCircuits LedgerRules.Criterion LedgerRules.VoidMachine List
open Term (ofList)
inductive F2 (R : Term → Term → Prop) : List Term → List Term → Prop
  | nil : F2 R [] [] | cons {a b l l'} : R a b → F2 R l l' → F2 R (a :: l) (b :: l')
section
variable {R : Term → Term → Prop} {l l' m m' : List Term}
theorem F2.app (h : F2 R l l') (k : F2 R m m') : F2 R (l ++ m) (l' ++ m') := by induction h with | nil => exact k | cons a _ i => exact .cons a i
theorem F2.rev (h : F2 R l l') : F2 R l.reverse l'.reverse := by
  induction h with | nil => exact .nil | cons a _ i => rw [reverse_cons, reverse_cons]; exact i.app (.cons a .nil)
theorem F2.third (s : ∀ a b, R a b → R (sg a) (sg b)) : ∀ {l l'}, F2 R l l' → F2 R (third l) (third l')
  | _, _, .nil => .nil | _, _, .cons a .nil => .cons a .nil | _, _, .cons a (.cons b .nil) => .cons a (.cons b .nil)
  | _, _, .cons a (.cons b (.cons c h)) => .cons a (.cons b (.cons (s _ _ c) (F2.third s h)))
theorem F2.tau (s : ∀ a b, R a b → R (sg a) (sg b)) (n : ∀ a b k, R a b → (a = .num k ↔ b = .num k)) (t) (h : F2 R l l') : F2 R (tau t l) (tau t l') := by
  have i : ∀ a b, R a b → isN a = isN b := fun a b r => by
    cases a <;> cases b <;> first | rfl | exact nomatch (n _ _ _ r).1 rfl | exact nomatch (n _ _ _ r).2 rfl
  unfold LiteralVoids.tau; split
  · rcases h with _ | ⟨a, _ | ⟨b, _ | ⟨c, h⟩⟩⟩
    · exact .nil
    · exact .cons a .nil
    · refine .cons a (.cons ?_ .nil); simp only [sr, n _ _ 0 a]; split; exact b; exact s _ _ b
    · exact .cons a (.cons b (.cons c h))
  · split
    · have h0 := h
      rcases h with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨j, _ | ⟨k, _ | ⟨o, h⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try exact h0
      dsimp only; rw [i _ _ d]; split; exact h0
      exact .cons a (.cons b (.cons c (.cons d (.cons e (.cons (s _ _ g) (.cons j (.cons k (.cons o (h.rev.third s).rev))))))))
    · exact h
theorem F2.map {g : Term → Term} : F2 (fun a b => b = g a) l l' ↔ l' = l.map g :=
  ⟨fun h => by induction h with | nil => rfl | cons a _ i => rw [a, i]; rfl, fun h => by subst h; induction l with | nil => exact .nil | cons _ _ i => exact .cons rfl i⟩
theorem F2.cl {S} : F2 (C2 S) l l' ↔ Cl S true (ofList l) (ofList l') :=
  ⟨fun h => by induction h with | nil => exact .nil | cons a _ i => exact .cons a i, fun h => by
    obtain ⟨z, p, a, b⟩ := h.unlist; rw [list_inj a, list_inj b]; clear a b h
    induction z with | nil => exact .nil | cons y z i => exact .cons (p y (.head _)) (i fun y m => p y (.tail _ m))⟩
theorem F2.all {Q : Term → Prop} : F2 (fun a b => Q a ∧ a = b) l l' ↔ (∀ x ∈ l, Q x) ∧ l = l' :=
  ⟨fun h => by induction h with | nil => exact ⟨nofun, rfl⟩ | cons a _ i => exact ⟨forall_mem_cons.2 ⟨a.1, i.1⟩, by rw [a.2, i.2]⟩,
   fun h => by obtain ⟨h, rfl⟩ := h; induction l with | nil => exact .nil | cons _ _ i => exact .cons ⟨h _ (.head _), rfl⟩ (i fun x m => h x (.tail _ m))⟩
end
theorem sg_sg (x) : sg (sg x) = x := by unfold sg; split; simp [*]; split <;> simp [*]
theorem sr_sr (r x) : sr r (sr r x) = x := by unfold sr; split; rfl; exact sg_sg x
theorem third2 : ∀ l, third (third l) = l
  | [] | [_] | [_, _] => rfl | _ :: _ :: _ :: r => by simp only [third, sg_sg, third2 r]
theorem tau2 (t l) : tau t (tau t l) = l := by
  by_cases k : t = DomainTagNumber.k
  · rcases l with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp [tau, k, sr_sr]
  · by_cases d : t = DomainTagNumber.dig
    · subst d; rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨j, _ | ⟨k, _ | ⟨o, h⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> try rfl
      cases e : isN d <;> simp [tau, e, sg_sg, third2, show DomainTagNumber.dig ≠ DomainTagNumber.k by decide]
    · simp only [tau, k, d, if_false]
abbrev G := F tau
theorem G_adv {x i} : G x = .adv i ↔ x = .adv i := by cases x <;> simp [F]
theorem G_sg (x) : sg (G x) = G (sg x) := by simp only [sg, Rule.F_num, G_adv]; split; rfl; split <;> rfl
theorem G_tau (t l) : tau t (l.map G) = (tau t l).map G :=
  F2.map.1 ((F2.map.2 rfl).tau (fun _ _ e => by rw [e, G_sg]) (fun _ _ _ e => by rw [e, Rule.F_num]) t)
theorem G_G : ∀ x, G (G x) = x := F_inv fun t l h => by rw [← G_tau, tau2, map_map, map_congr_left (f := _ ∘ _) (g := id) h, map_id]
theorem cl_G {S S'} (m : ∀ x y, S x y → C2 S' (G x) (G y)) (u : BiU S') {l x y} (c : Cl S l x y) : Cl S' l (G x) (G y) := by
  induction c with
  | base s => exact m _ _ s
  | num => exact .num _ | adv => exact .adv _ | nil => exact .nil
  | cons _ _ i j => exact .cons i j
  | h g c i =>
    obtain ⟨z, p, rfl, rfl⟩ := c.unlist
    rw [G, F_list, F_list] at i; rw [G, F_h, F_h]
    refine .h g (F2.cl.1 ((F2.cl.2 i).tau (fun a b r => ?_) (fun _ _ k r => u _ _ _ _ r (.num k)) g))
    simp only [sg, u _ _ _ _ r (.num 0), u _ _ _ _ r (.adv 0)]; split; exact .adv _; split; exact .num _; exact r
theorem oeq_G {l0 l1 m0 m1 d d'} (h : OEq l0 l1 d d') (o0 : ∀ x y, m0 x y = l0 (G x) (G y)) (o1 : ∀ x y, m1 x y = l1 (G x) (G y)) : OEq m0 m1 (dmap G d) (dmap G d') := by
  obtain ⟨_, u, o⟩ := oeq_iff.1 h
  have j : ∀ {x y}, G x = G y → x = y := fun {x y} e => by rw [← G_G x, e, G_G]
  have c : ∀ {x y}, C2 (fun x y => C2 (Z d d') (G x) (G y)) x y → C2 (Z d d') (G x) (G y) := cl_G (fun _ _ => id) u
  refine oeq_of (S := fun x y => C2 (Z d d') (G x) (G y)) (fun _ _ _ _ x y => ?_) (fun _ _ _ _ x y => ?_) (Rule.pr_f (oeq_pr h) fun _ _ s => .base ?_)
  · have := u _ _ _ _ (c x) (c y); exact ⟨fun e => j (this.1 (e ▸ rfl)), fun e => j (this.2 (e ▸ rfl))⟩
  · rw [o0, o1]; exact o _ _ _ _ (c x) (c y)
  · rw [G_G, G_G]; exact .base s
theorem built_G {q q' : Term → Bool} (m : ∀ x, q x = true → q' (G x) = true) : ∀ x l, Term.built q l x = true → Term.built q' l (G x) = true := by
  intro x
  induction x with
  | cons x y i j => intro l; cases l <;> simp only [Term.built, F, Bool.and_eq_true]; exact nofun; exact .imp (i _) (j _)
  | h g x i =>
    intro l; cases l; rotate_left; exact nofun
    refine fun h => Bool.or_eq_true_iff.2 ((Bool.or_eq_true_iff.1 h).imp (m _) fun h => ?_)
    have := i _ h; obtain ⟨z, _, rfl, _⟩ := (built_cl _ _ h).unlist
    simp only [args_list, if_true, F_list, built_ofList, all_eq_true] at this ⊢
    refine ((F2.all (Q := fun x => Term.built q' false x = true)).1 (((F2.all (Q := fun x => Term.built q' false x = true)).2 ⟨this, rfl⟩).tau (fun a b r => ⟨?_, by rw [r.2]⟩) (fun _ _ _ r => by rw [r.2]) g)).1
    unfold sg; split; rfl; split; rfl; exact r.1
  | seed | coin => intro l; cases l; exact m _; exact id
  | _ => intro l; cases l <;> exact id
theorem known_G {K x} : Term.known K x = true → Term.known (K.map G) (G x) = true := built_G (fun _ h => contains_iff_mem.2 (mem_map_of_mem (contains_iff_mem.1 h))) x false
variable (P : Par) (s : Acct)
/-- names to keys -/
def g : Term → Term
  | .seed p => if p = s.1 then .h DomainTagNumber.key (ofList [.seed p]) else .seed p
  | .coin i j => if i = 2 ∧ j ≠ 0 ∧ j ≠ s.2 + 1 then zk P s (j - 1) else .coin i j
  | .adv 0 => zk P s s.2 | .adv (n + 1) => .adv n
  | .cons a b => .cons (g a) (g b)
  | .h t a => .h t (g a)
  | x => x
def f (x : Term) : Term := g P s (G x)
variable {P s}
theorem zk_eq (j) : ∃ w, zk P s j = .h 3 (.cons w (.cons (.h DomainTagNumber.nk (.cons (.h DomainTagNumber.key (.cons (.h DomainTagNumber.key (.cons (.seed s.1) (.cons (.num 4) (.cons (.num 0) .nil)))) (.cons (.num 2) (.cons (.num j) .nil)))) .nil)) .nil)) := ⟨_, rfl⟩
theorem zk_inj {i j} (e : zk P s i = zk P s j) : i = j := by
  obtain ⟨_, a⟩ := zk_eq (P := P) (s := s) i; obtain ⟨_, b⟩ := zk_eq (P := P) (s := s) j; rw [a, b] at e; simp at e; exact Int.ofNat_inj.1 e.2
theorem zk_wf (j) : (zk P s j).wf = true := by simp only [zk, PK.pk, u]; split <;> rfl
theorem g_list : ∀ l, g P s (ofList l) = ofList (l.map (g P s)) | [] => rfl | _ :: l => congrArg (Term.cons _) (g_list l)
/-- the forms of an image -/
theorem g_form (x) : (x = .seed s.1 ∧ g P s x = .h DomainTagNumber.key (ofList [.seed s.1])) ∨ (∃ j, x = nm s j ∧ g P s x = zk P s j) ∨ (∃ n, x = .adv (n + 1) ∧ g P s x = .adv n) ∨
    (∃ a b, x = .cons a b) ∨ (∃ t a, x = .h t a) ∨ (g P s x = x ∧ x ≠ .seed s.1 ∧ (x.rank < 2 ∨ x.rank = 3 ∨ x.rank = 4)) := by
  cases x with
  | seed p => by_cases e : p = s.1 <;> simp [g, e, Term.rank]
  | coin i j =>
    by_cases e : i = 2 ∧ j ≠ 0 ∧ j ≠ s.2 + 1
    · exact .inr (.inl ⟨j - 1, by rw [nm, if_neg (by omega), e.1]; congr 1; omega, if_pos e⟩)
    · exact .inr (.inr (.inr (.inr (.inr ⟨if_neg e, nofun, .inl (Nat.lt_succ_self _)⟩))))
  | adv n => cases n; exact .inr (.inl ⟨s.2, (if_pos rfl).symm, rfl⟩); exact .inr (.inr (.inl ⟨_, rfl, rfl⟩))
  | _ => simp [g, Term.rank]
theorem g_cons {x a b} (e : g P s x = .cons a b) : ∃ u v, x = .cons u v ∧ g P s u = a ∧ g P s v = b := by
  rcases g_form (P := P) (s := s) x with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨h, _, k⟩ <;> try (rw [h] at e; cases e)
  · cases e; exact ⟨_, _, rfl, rfl, rfl⟩
  · cases e
  · simp [Term.rank] at k
theorem g_seed {x} : g P s x ≠ .seed s.1 := fun e => by
  rcases g_form (P := P) (s := s) x with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨h, k, _⟩ <;> first | exact k (h ▸ e) | (rw [h] at e; cases e) | cases e
theorem g_h {x t a} (e : g P s x = .h t a) : (∃ u, x = .h t u ∧ g P s u = a) ∨ (x = .seed s.1 ∧ t = DomainTagNumber.key ∧ a = ofList [.seed s.1]) ∨ ∃ j, x = nm s j ∧ .h t a = zk P s j := by
  rcases g_form (P := P) (s := s) x with ⟨k, h⟩ | ⟨_, k, h⟩ | ⟨_, _, h⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨h, _, k⟩
  · rw [h] at e; cases e; exact .inr (.inl ⟨k, rfl, rfl⟩)
  · exact .inr (.inr ⟨_, k, e.symm.trans h⟩)
  · rw [h] at e; cases e
  · cases e
  · cases e; exact .inl ⟨_, rfl, rfl⟩
  · rw [h] at e; cases e; simp [Term.rank] at k
theorem no_key {t a} : g P s (.h t a) ≠ .h DomainTagNumber.key (ofList [.seed s.1]) := fun e => let ⟨_, _, _, h, _⟩ := g_cons (Term.h.inj e).2; g_seed h
theorem no_zk {t a j} : g P s (.h t a) ≠ zk P s j := fun e => by
  obtain ⟨_, z⟩ := zk_eq (P := P) (s := s) j; rw [z] at e
  obtain ⟨_, _, _, _, e⟩ := g_cons (Term.h.inj e).2; obtain ⟨_, _, _, e, _⟩ := g_cons e
  rcases g_h e with ⟨_, _, e⟩ | ⟨_, k, _⟩ | ⟨_, _, k⟩; rotate_left; cases k; cases k
  obtain ⟨_, _, _, e, _⟩ := g_cons e
  rcases g_h e with ⟨_, _, e⟩ | ⟨_, _, k⟩ | ⟨_, _, k⟩; rotate_left; cases k; cases k
  obtain ⟨_, _, _, e, _⟩ := g_cons e
  rcases g_h e with ⟨_, _, e⟩ | ⟨_, _, k⟩ | ⟨_, _, k⟩; rotate_left; cases k; cases k
  obtain ⟨_, _, _, e, _⟩ := g_cons e; exact g_seed e
theorem g_inj {x y} : g P s x = g P s y → x = y := by
  have at_ : ∀ x : Term, x.rank < 5 → ∀ y, g P s x = g P s y → x = y := fun x r y e => by
    rcases g_form (P := P) (s := s) x with ⟨k, h⟩ | ⟨j, k, h⟩ | ⟨_, k, h⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨h, k, k'⟩ <;> try (simp [Term.rank] at r; done)
    · rcases g_h (e.symm.trans h) with ⟨_, rfl, _⟩ | ⟨q, _⟩ | ⟨_, _, q⟩; exact absurd (e.symm.trans h) no_key; exact k.trans q.symm; cases q
    · obtain ⟨_, z⟩ := zk_eq (P := P) (s := s) j
      rcases g_h (e.symm.trans (h.trans z)) with ⟨_, rfl, _⟩ | ⟨_, q, _⟩ | ⟨_, q, q'⟩; exact absurd (e.symm.trans h) no_zk; cases q
      rw [k, q, zk_inj (z.trans q')]
    · rw [h] at e
      rcases g_form (P := P) (s := s) y with ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, q, h⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨h, _, q⟩ <;> first | (cases e; done) | (rw [h] at e; cases e)
      · rw [k, q]
      · simp [Term.rank] at q
    · rw [h] at e
      rcases g_form (P := P) (s := s) y with ⟨_, q⟩ | ⟨_, _, q⟩ | ⟨_, _, q⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨q, _⟩ <;>
        first | exact e.trans q | (rw [e.trans q] at k'; simp [Term.rank, zk, PK.pk, symOps] at k'; done) | (rw [e] at k'; simp [Term.rank, g] at k')
  induction x generalizing y with
  | cons a b i j => intro e; obtain ⟨_, _, rfl, u, v⟩ := g_cons e.symm; rw [i u.symm, j v.symm]
  | h t a i =>
    intro e
    rcases g_h e.symm with ⟨_, rfl, u⟩ | ⟨_, rfl, u⟩ | ⟨_, _, u⟩
    · rw [i u.symm]
    · exact absurd (congrArg (Term.h _) u) no_key
    · exact absurd u no_zk
  | _ => exact at_ _ (by simp [Term.rank]) _
theorem cl_g {S S'} (m : ∀ x y, S x y → C2 S' (g P s x) (g P s y)) (z : C2 S' (zk P s s.2) (zk P s s.2)) {l x y} (c : Cl S l x y) : Cl S' l (g P s x) (g P s y) := by
  induction c with
  | base s => exact m _ _ s
  | num => exact .num _ | adv n => cases n; exact z; exact .adv _
  | nil => exact .nil | cons _ _ i j => exact .cons i j | h g c i => exact .h g i
theorem cl_back {S S'} (m : ∀ x y, S' x y → ∃ a b, C2 S a b ∧ g P s a = x ∧ g P s b = y) {l x y} (c : Cl S' l x y) : ∃ a b, Cl S l a b ∧ g P s a = x ∧ g P s b = y := by
  induction c with
  | base s => exact m _ _ s
  | num k => exact ⟨_, _, .num k, rfl, rfl⟩ | adv n => exact ⟨_, _, .adv (n + 1), rfl, rfl⟩ | nil => exact ⟨_, _, .nil, rfl, rfl⟩
  | cons _ _ i j => obtain ⟨_, _, i, rfl, rfl⟩ := i; obtain ⟨_, _, j, rfl, rfl⟩ := j; exact ⟨_, _, .cons i j, rfl, rfl⟩
  | h t _ i => obtain ⟨_, _, i, rfl, rfl⟩ := i; exact ⟨_, _, .h t i, rfl, rfl⟩
theorem dw {φ : Term → Term} (d) : (dmap φ d).words = d.words.map φ := by induction d <;> simp_all [dmap, Doc.words]
theorem dsk {φ : Term → Term} (d) : (dmap φ d).skel = d.skel := by induction d <;> simp_all [dmap, Doc.skel]
theorem z_map {φ : Term → Term} {d d' x y} : Z (dmap φ d) (dmap φ d') x y ↔ ∃ a b, Z d d' a b ∧ φ a = x ∧ φ b = y := by
  simp only [Z, dw, zip_map, mem_map, Prod.exists, Prod.map, Prod.mk.injEq]
theorem oeq_g {l0 l1 m0 m1 d d'} (z : d.skel = d'.skel → Z d d' (.adv 0) (.adv 0)) (o0 : ∀ x y, m0 (g P s x) (g P s y) = l0 x y) (o1 : ∀ x y, m1 (g P s x) (g P s y) = l1 x y) :
    OEq l0 l1 d d' ↔ OEq m0 m1 (dmap (g P s) d) (dmap (g P s) d') := by
  rw [oeq_iff, oeq_iff, dsk, dsk]; refine and_congr_right fun e => ⟨fun ⟨u, o⟩ => ?_, fun ⟨u, o⟩ => ?_⟩
  · have c := fun {x y} => cl_back (P := P) (s := s) (S := Z d d') (l := false) (x := x) (y := y) fun _ _ h => let ⟨a, b, h, k⟩ := z_map.1 h; ⟨a, b, .base h, k⟩
    constructor <;> intro _ _ _ _ x0 y0 <;> obtain ⟨_, _, x, rfl, rfl⟩ := c x0 <;> obtain ⟨_, _, y, rfl, rfl⟩ := c y0
    · exact ⟨fun e => congrArg _ ((u _ _ _ _ x y).1 (g_inj e)), fun e => congrArg _ ((u _ _ _ _ x y).2 (g_inj e))⟩
    · rw [o0, o1]; exact o _ _ _ _ x y
  · have c := fun {x y} => cl_g (P := P) (s := s) (S := Z d d') (l := false) (x := x) (y := y) (fun _ _ h => .base (z_map.2 ⟨_, _, h, rfl, rfl⟩)) (.base (z_map.2 ⟨_, _, z e, rfl, rfl⟩))
    exact ⟨fun _ _ _ _ x y => let k := u _ _ _ _ (c x) (c y); ⟨fun e => g_inj (k.1 (e ▸ rfl)), fun e => g_inj (k.2 (e ▸ rfl))⟩, fun _ _ _ _ x y => by rw [← o0, ← o1]; exact o _ _ _ _ (c x) (c y)⟩
theorem built_g {q q' : Term → Bool} (m : ∀ x, Proper x → q x = true → Term.built q' false (g P s x) = true) (z : Term.built q' false (zk P s s.2) = true) :
    ∀ x l, Term.built q l x = true → Term.built q' l (g P s x) = true := by
  intro x
  induction x with
  | cons x y i j => intro l; cases l <;> simp only [Term.built, g, Bool.and_eq_true]; exact nofun; exact .imp (i _) (j _)
  | h t x i => intro l; cases l; rotate_left; exact nofun
               exact fun h => (Bool.or_eq_true_iff.1 h).elim (m _ trivial) fun h => Bool.or_eq_true_iff.2 (.inr (i _ h))
  | seed | coin => intro l; cases l; exact m _ trivial; exact nofun
  | adv n => intro l; cases l; cases n; exact fun _ => z; exact id; exact nofun
  | _ => intro l; cases l <;> exact id
theorem g_prop {x} : Proper (g P s x) ↔ Proper x := by
  cases x with
  | seed | coin => simp only [g]; split <;> exact .rfl
  | adv n => cases n <;> exact .rfl
  | _ => exact .rfl
theorem known_flt {K x} (h : Term.known K x = true) : Der (fun a => a ∈ K ∧ Proper a) x := by
  have : ∀ x l, Term.built K.contains l x = true → Term.built (fun a => K.contains a && a.rank != 4 && a.rank != 5) l x = true := fun x => by
    induction x <;> intro l <;> cases l <;> simp_all [Term.built, Term.rank] <;> (intro h; rcases h with h | h <;> simp_all)
  exact Der.mono (fun a m => .base (by cases a <;> simp_all [Term.rank, Proper])) (built_cl x false (this x false h))
/-! the statements on f -/
theorem f_h (t l) : f P s (.h t (ofList l)) = .h t (ofList ((tau t l).map (f P s))) := by
  rw [f, G, F_h, G_tau, g, g_list, map_map]; rfl
theorem f_num (k) : f P s (.num k) = .num k := rfl
theorem f_seed {p} (h : p ≠ s.1) : f P s (.seed p) = .seed p := if_neg h
theorem f_seeds : f P s (.seed s.1) = .h DomainTagNumber.key (ofList [.seed s.1]) := if_pos rfl
theorem f_coin {i j} (h : i ≠ 2 ∨ j = 0) : f P s (.coin i j) = .coin i j := if_neg (by omega)
theorem f_nm (j) : f P s (nm s j) = zk P s j := by unfold nm; split; subst j; rfl; exact if_pos (by omega)
theorem inj {x y} (e : f P s x = f P s y) : x = y := by rw [← G_G x, g_inj e, G_G]
theorem f_isnum {x k} : f P s x = .num k ↔ x = .num k := ⟨fun e => inj (y := .num k) e, fun e => by rw [e]; rfl⟩
theorem map_f (K : List Term) : K.map (f P s) = (K.map G).map (g P s) := map_map.symm
theorem known_up {K x} (h : Term.known (K.map (f P s)) (f P s x) = true) : Term.known K x = true := by
  rw [map_f] at h
  obtain ⟨a, b, c, e, _⟩ := cl_back (P := P) (s := s) (S := fun a _ => Term.known (K.map G) a = true) (fun _ _ ⟨⟨m, p⟩, e⟩ => by
    obtain ⟨a, m', rfl⟩ := mem_map.1 m; exact ⟨a, a, .base (Criterion.known_mem m' (g_prop.1 p)), rfl, e⟩) (known_flt h)
  have := known_G (cl_built (fun _ _ => id) c); rw [g_inj e, G_G] at this
  simpa [Function.comp_def, G_G] using this
theorem known_dn {K x} (z : .adv 0 ∈ K) (h : Term.known K x = true) : Term.known (K.map (f P s)) (f P s x) = true :=
  map_f K ▸ built_g (fun _ p m => Criterion.known_mem (mem_map_of_mem (contains_iff_mem.1 m)) (g_prop.2 p))
    (Criterion.known_mem (mem_map.2 ⟨.adv 0, mem_map.2 ⟨.adv 0, z, rfl⟩, rfl⟩) trivial) _ false (known_G h)
theorem wf_f {x} (h : x.wf = true) : (f P s x).wf = true :=
  built_g (fun x _ h => by cases x <;> first | (cases h; done) | (simp only [g]; split <;> first | rfl | exact zk_wf _)) (zk_wf _) _ false
    (built_G (q' := fun | .seed _ => true | .coin _ _ => true | _ => false) (fun x h => by cases x <;> first | exact h | cases h) x false h)
theorem oeq {l0 l1 m0 m1 d d'} (z : d.skel = d'.skel → Z d d' (.adv 0) (.adv 0)) (o0 : ∀ x y, m0 (f P s x) (f P s y) = l0 x y) (o1 : ∀ x y, m1 (f P s x) (f P s y) = l1 x y) :
    OEq l0 l1 d d' ↔ OEq m0 m1 (dmap (f P s) d) (dmap (f P s) d') := by
  have a : ∀ d, dmap (f P s) d = dmap (g P s) (dmap G d) := fun d => by induction d <;> simp_all [dmap, f]
  have b : ∀ d, dmap G (dmap G d) = d := fun d => by induction d <;> simp_all [dmap, G_G]
  rw [a, a, ← oeq_g (l0 := fun x y => l0 (G x) (G y)) (l1 := fun x y => l1 (G x) (G y)) (fun e => z_map.2 ⟨_, _, z (by rwa [dsk, dsk] at e), rfl, rfl⟩)
    (fun x y => by rw [← o0, f, f, G_G, G_G]) fun x y => by rw [← o1, f, f, G_G, G_G]]
  exact ⟨fun h => oeq_G h (fun _ _ => rfl) fun _ _ => rfl, fun h => b d ▸ b d' ▸ oeq_G h (fun _ _ => by rw [G_G, G_G]) fun _ _ => by rw [G_G, G_G]⟩
open Classical in
variable (P s) in
noncomputable def finv (y : Term) : Term := if h : ∃ x, f P s x = y then h.choose else .adv 0
theorem finv_f (x) : finv P s (f P s x) = x := by have h : ∃ y, f P s y = f P s x := ⟨x, rfl⟩; rw [finv, dif_pos h]; exact inj h.choose_spec
theorem finv_num {y k} (e : finv P s y = .num k) : y = .num k := by
  unfold finv at e; split at e; next h => rw [← h.choose_spec, e]; rfl
  cases e
theorem pull_ord_f {m} (t : StrictTotal m) : StrictTotal fun x y => m (f P s x) (f P s y) := ⟨fun _ => t.1 _, fun _ _ _ => t.2.1 _ _ _, fun _ _ => (t.2.2 _ _).imp_left inj⟩
theorem pull_ends {l m} (o : ∀ x y, m (f P s x) (f P s y) = l x y) (e : Ends (symOps m)) : Ends (symOps l) := fun x =>
  ⟨fun h => (o ..).symm.trans ((e (f P s x)).1 fun q => h (f_isnum.1 q)), fun h => (o ..).symm.trans ((e (f P s x)).2 fun q => h (f_isnum.1 q))⟩
theorem tau_ord (a) (l : List Nat) : tau DomainTagNumber.dig (a :: l.map fun i : Nat => .num i) = a :: l.map fun i : Nat => .num i := by
  rcases l with _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨g, _ | ⟨j, _ | ⟨k, _ | ⟨o, h⟩⟩⟩⟩⟩⟩⟩⟩ <;> rfl
theorem third_id : ∀ {l}, (∀ x ∈ l, sg x = x) → third l = l
  | [], _ | [_], _ | [_, _], _ => rfl
  | _ :: _ :: k :: r, h => by rw [third, h k (by simp), third_id fun x m => h x (by simp [m])]
theorem sg_h (t a) : sg (.h t a) = .h t a := rfl
theorem tau_view (a b c t y m ch e h n) {cms : List Term} (k : ∀ x ∈ cms, ∃ u, x = .h DomainTagNumber.cm u) (outs : List (Term × Nat × Term)) :
    tau DomainTagNumber.dig (a :: b :: c :: .h t y :: m :: ch :: e :: h :: n :: (cms ++ outs.flatMap fun y => [y.1, .num y.2.1, y.2.2])) =
      a :: b :: c :: .h t y :: m :: sg ch :: e :: h :: n :: (cms ++ outs.flatMap fun y => [sg y.1, .num y.2.1, y.2.2]) := by
  have : ∀ (o : List (Term × Nat × Term)) r, third ((o.flatMap fun y => [y.1, .num y.2.1, y.2.2]).reverse ++ r) = (o.flatMap fun y => [sg y.1, .num y.2.1, y.2.2]).reverse ++ third r := fun o => by
    induction o with | nil => exact fun _ => rfl | cons y o i => intro r; simp only [flatMap_cons, reverse_append, append_assoc, i]; rfl
  show _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: (third _).reverse = _
  rw [reverse_append, this, third_id fun x m => let ⟨_, e⟩ := k x (mem_reverse.1 m); e ▸ rfl, reverse_append, reverse_reverse, reverse_reverse]
theorem push {l} (t : StrictTotal l) : ∃ m, StrictTotal m ∧ (∀ x y, m (f P s x) (f P s y) = l x y) ∧ (Ends (symOps l) → Ends (symOps m)) := by
  refine ⟨_, pull_ord t (finv P s), fun x y => ?_, fun e x => ?_⟩
  · rw [pull, finv_f, finv_f]
    by_cases e : x = y
    · rw [e, ltOk.irrefl, Bool.and_false, Bool.or_false]
    · rw [beq_false_of_ne e, Bool.false_and, Bool.or_false]
  · have b : ∀ k, finv P s (.num k) = .num k := fun k => finv_f (.num k)
    exact ⟨fun a => Bool.or_eq_true_iff.2 (.inl (by erw [b]; exact (e _).1 fun q => a (finv_num q))), fun a => Bool.or_eq_true_iff.2 (.inl (by erw [b]; exact (e _).2 fun q => a (finv_num q)))⟩
end LedgerRules.LiteralVoids
