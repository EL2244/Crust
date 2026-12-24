import Model.TR.SlF
namespace E2E.TR
set_option linter.unusedSectionVars false
open Lean.Grind MM Fields Classical Skel E2E E2E.RO Dist
variable {K : Kem1} [Tb K] {c : Cx} {x : SB K} {z : RW K} {σ : Sh K}

theorem Same.dueAt (hs : Same x z) (k : KN K) (i j th w) : dueAt z.x.1 (k, .vtag i j th w) = dueAt x.1 (k, .vtag i j th w) := by
  have e : ({ Se.re x.1 z.x.1.τ z.x.1.pend with
      priv := ((k, .vtag i j th w), (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)) :: (Se.re x.1 z.x.1.τ z.x.1.pend).priv } : ISt K) =
    Se.re { x.1 with priv := ((k, .vtag i j th w), (fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0)) :: x.1.priv } z.x.1.τ z.x.1.pend := by
    simp [Se.re, List.filter_cons, hid]
  rw [Se.same_eq hs]; unfold TR.dueAt; dsimp only
  rw [Se.re_priv _ _ _ (k := (k, .vtag i j th w)) rfl, e, Se.re_due]
theorem Same.bytes (hs : Same x z) (n : KN K) : z.x.1.bytes n = x.1.bytes n := by rw [Se.same_eq hs]; exact Se.re_bytes ..
theorem mem_dueAt {b : ISt K} {k : GK K} {n : KN K} : n ∈ dueAt b k ↔ isVal k.1 = false ∧ look b.priv k = none ∧ n ∈ b.names ∧
    ∃ th i w ids l, n = .vk th i w ids l ∧ look b.opened n = none ∧
      ∀ u ∈ ids.zip l, b.Known th i w u ∨ (u.2, KCall.vtag u.1 i th w) = k := by
  unfold dueAt; split
  · rename_i h
    rw [mem_due]; unfold Due' ISt.Known
    simp only [h.1, h.2, true_and, Se.some_cons, _root_.or_assoc]
  · rename_i h; exact ⟨nofun, fun q => absurd ⟨q.1, q.2.1⟩ h⟩
theorem nodup_dueAt (b : ISt K) (k : GK K) : (dueAt b k).Nodup := by
  unfold dueAt; split
  · exact Se.nodup_erase _ _ (Nat.le_refl _)
  · exact .nil
theorem patch_filter (n : KN K) (m : Inner) {l l' : List (Pend K)} (h : l.map blankP = l'.map blankP) (hm : ∀ e ∈ l, e.sk = n → e.m = m) :
    l.filter (·.sk = n) = (l'.map fun e => if e.sk = n then { e with m := m } else e).filter (·.sk = n) := by
  induction l generalizing l' with
  | nil => cases l' with | nil => rfl | cons => cases h
  | cons a l ih =>
    cases l' with
    | nil => cases h
    | cons b l' =>
      rw [List.map_cons, List.map_cons] at h; injection h with h1 h2
      have ih := ih h2 fun e he => hm e (List.mem_cons_of_mem _ he)
      have e1 : a.sk = b.sk := congrArg (·.1.sk) h1
      rw [List.map_cons]
      by_cases q : b.sk = n
      · have : a = { b with m := m } := by
          have := hm a List.mem_cons_self (e1.trans q); have h1 := congrArg (·.1) h1
          cases a; cases b; simp only [blankP, Pend.mk.injEq] at h1 this ⊢; simp [h1, this]
        rw [if_pos q, List.filter_cons_of_pos (by simp [e1, q]), List.filter_cons_of_pos (by simp [q]), ih, this]
      · rw [if_neg q, List.filter_cons_of_neg (by simp [e1, q]), List.filter_cons_of_neg (by simp [q]), ih]
theorem Same.fail_filter (hs : Same x z) {n : KN K} (hn : isFail n = true) :
    x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n) := Se.fail_filter hs hn
theorem Tri.vtag (hs : Same x z) (so : Sound x) (h : Nat) (i j : Id) (th : Y) (w : Wt)
    (hp : ∀ n ∈ dueAt x.1 (x.1.name h, .vtag i j th w), x.1.pend.filter (·.sk = n) = z.x.1.pend.filter (·.sk = n)) :
    Tri c No (getBig (.eval h (.vtag i j th w))) (loc c.cd c.nk c.cm σ (getBig (.eval h (.vtag i j th w)))) x z fun a y b v =>
      b = a ∧ SealStep x z y v ∧ VtagOut x z h (.vtag i j th w) y v := Se.tri_vtag hs so h i j th w hp
theorem Tri.vkey (hs : Same x z) (so : Sound x) (th : Y) (i : Id) (w : Wt) (l : List (Id × Nat))
    (one : ∀ ids u, .vk th i w ids u ∈ x.1.names → look x.1.opened (.vk th i w ids u) = none → ∃ r : List (Id × KN K),
      r.length = l.length ∧ (∀ e ∈ (l.map fun a => (a.1, x.1.name a.2)).zip r, CompN x th i w e.1 e.2) ∧
      ids = r.map (·.1) ∧ u = r.map (·.2)) :
    Tri c No (getH (.vkey th i w l)) (loc c.cd c.nk c.cm σ (getH (.vkey th i w l))) x z fun k y k' v =>
      k' = k ∧ SealStep x z y v ∧ VkeyOut x z th i w l k y v := Se.tri_vkey hs so th i w l one
theorem Tri.sealV (hs : Same x z) (so : Sound x) (h : Nat) (th : Y) (i : Id) (m m' ph : Inner) (hs' : List Nat)
    (hn : ∃ ids u, x.1.name h = .vk th i false ids u) (sec : ∀ a ∈ hs', Secret (x.1.name a))
    (nd : ((x.1.pend.filter (!isFail ·.sk)).map (·.sk)).Nodup)
    (h1 : ∀ d ∈ x.1.pend, d.sk = x.1.name h → d.m = m ∧ d.hs = hs'.map x.1.name) (sh : m.shape = ph.shape)
    (hm : m' = if x.1.bytes (x.1.name h) = none then ((z.x.1.pend.find? (·.sk = x.1.name h)).map (·.m)).getD ph else m) :
    Tri c No (getBytes (.seal h th i false m hs')) (loc c.cd c.nk c.cm σ (getBytes (.seal h th i false m' hs'))) x z fun a y a' v =>
      a' = a ∧ SealStep x z y v ∧ SealV x (x.1.name h) m (hs'.map x.1.name) y := Se.tri_sealV hs so h th i _ (.inl rfl) m m' ph hs' hn sec nd h1 sh hm
theorem Tri.sealP (hs : Same x z) (so : Sound x) (h : Nat) (th : Y) (i : Id) (m m' ph : Inner)
    (hn : ∃ ids u, x.1.name h = .vk th i none ids u) (nd : ((x.1.pend.filter (!isFail ·.sk)).map (·.sk)).Nodup)
    (h1 : ∀ d ∈ x.1.pend, d.sk = x.1.name h → d.m = m ∧ d.hs = []) (sh : m.shape = ph.shape)
    (hm : m' = if x.1.bytes (x.1.name h) = none then ((z.x.1.pend.find? (·.sk = x.1.name h)).map (·.m)).getD ph else m) :
    Tri c No (getBytes (.seal h th i none m [])) (loc c.cd c.nk c.cm σ (getBytes (.seal h th i none m' []))) x z fun a y a' v =>
      a' = a ∧ SealStep x z y v ∧ SealV x (x.1.name h) m [] y :=
  Se.tri_sealV hs so h th i _ (.inr rfl) m m' ph [] hn (fun _ q => nomatch q) nd h1 sh hm
theorem Tri.sealF (hs : Same x z) (so : Sound x) (h : Nat) (th : Y) (i : Id) (m : Inner) (hs' : List Nat)
    (hn : ∃ ids u, x.1.name h = .vk th i true ids u) (sec : ∀ a ∈ hs', Secret (x.1.name a))
    (h1 : ∀ d ∈ x.1.pend, d.sk = x.1.name h → d.m = m ∧ d.hs.length = hs'.length ∧ ∀ (k : Nat) a b, d.hs[k]? = some a →
      (hs'.map x.1.name)[k]? = some b → a = b ∨ (seedPos a = some k ∧ seedPos b = some k))
    (pos : ∀ e ∈ x.1.link, seedPos e.1 = seedPos e.2.1) :
    Tri c No (getBytes (.seal h th i true m hs')) (loc c.cd c.nk c.cm σ (getBytes (.seal h th i true m hs'))) x z fun a y a' v =>
      a' = a ∧ SealStep x z y v ∧ SealF x (x.1.name h) m (hs'.map x.1.name) y := Se.tri_sealF hs so h th i m hs' hn sec h1 pos
end E2E.TR
