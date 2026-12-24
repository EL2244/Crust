import Frm.ConNetSimInv
namespace Frm.Con
open Classical Lean.Grind Frm.Sig
variable {K X Y V In HX HY Pt : Type} [CommRing K] [Mod K X] [Mod K Y] {S : Sigma K X Y In HX HY} {early : Bool} {P : Pol Pt} {f : V → Y}
  {F : Front Pt In Y} {kk : Sess Pt In → Pt → X} {pre : Nat → V} {gv : List Pt} {ap : List (Appr Pt In)}
  {i : Pt} {s : Sess Pt In} {L : Pt → Nat}

theorem st_to (F : Front Pt In Y) (i s g s' j) : (F.to i s g).st s' j = if s' = s ∧ j = i then g else F.st s' j := by
  have := put2 F.st s i g s' j
  by_cases c : s' = s ∧ j = i
  · rw [if_pos c] at this ⊢; exact this
  · rw [if_neg c] at this ⊢; exact this

theorem FI.begin (h : FI S early P f F kk pre gv ap) (c0 : F.st s i = .idle)
    (c : P.cor i = false ∧ i ∈ gv ∧ P.ok s.2.1 ∧ i ∈ s.2.1 ∧ Approved ap i s.2.1 s.2.2) : FI S early P f (F.begin i s) kk pre gv ap := by
  have e : ∀ s' j, (F.begin i s).st s' j = if s' = s ∧ j = i then .com () F.cs.length else F.st s' j := st_to F i s _
  refine ⟨fun s' j a => ?_, fun s' j n a => ?_, fun s' j L a => ?_, fun j s' l a => ?_, fun z s' j L a b => ?_, fun n d a b => ?_⟩
  · rw [e] at a; split at a
    · next x => rw [x.1, x.2]; exact c
    · exact h.act _ _ a
  · rw [e] at a ⊢; split at a
    · next x => cases a; rw [if_pos x, x.1, x.2]; simp [Front.begin, Rnd.opn]
    · next x => rw [if_neg x]; exact get_app (h.own _ _ _ a) _
  · rw [e] at a; split at a
    · cases a
    · exact (h.lab _ _ _ a).app rfl
  · obtain ⟨L, p, q⟩ := h.log j s' l a
    refine ⟨L, ?_, q⟩
    rw [e, if_neg fun x => by rw [x.1, x.2, c0] at p; cases p]; exact p
  · rw [e] at a b; split at a
    · cases a
    · next x => rw [if_neg x] at b; exact h.ech z _ _ _ a b
  · rcases get_new a with a | ⟨rfl, rfl⟩
    · exact h.adv n d a b
    · rw [c.1] at b; cases b
theorem FI.list (h : FI S early P f F kk pre gv ap) (c0 : F.st s i = .com () (L i)) (c : F.Labels s L) :
    FI S early P f (F.list i s L) kk pre gv ap := by
  have e : ∀ s' j, (F.list i s L).st s' j = if s' = s ∧ j = i then .listed () L else F.st s' j := st_to F i s _
  refine ⟨fun s' j a => ?_, fun s' j n a => ?_, fun s' j L a => ?_, fun j s' l a => ?_, fun z s' j L a b => ?_, h.adv⟩
  · rw [e] at a; split at a
    · next x => rw [x.1, x.2]; exact h.act _ _ (by rw [c0]; nofun)
    · exact h.act _ _ a
  · rw [e] at a ⊢; split at a
    · next x => cases a; obtain ⟨rfl, rfl⟩ := x; rw [if_pos (And.intro rfl rfl)]; have := h.own s' j _ (by rw [c0]; rfl); rw [c0] at this; exact this
    · next x => rw [if_neg x]; exact h.own _ _ _ a
  · rw [e] at a; split at a
    · next x => cases a; rw [x.1]; exact c
    · exact h.lab _ _ _ a
  · rcases List.mem_cons.1 a with a | a
    · cases a; exact ⟨L, by rw [e, if_pos ⟨rfl, rfl⟩]; rfl, rfl⟩
    · obtain ⟨L', p, q⟩ := h.log j s' l a
      refine ⟨L', ?_, q⟩
      rw [e, if_neg fun x => by rw [x.1, x.2, c0] at p; cases p]; exact p
  · rw [e] at a b; split at a
    · next x => rw [if_pos x] at b; cases b
    · next x => rw [if_neg x] at b; exact fun j hj => (h.ech z _ _ _ a b j hj).imp id (List.mem_cons_of_mem _)
theorem get_mod {α : Type} (l : List α) (n m : Nat) (g : α → α) : (l.modify n g)[m]? = if n = m then l[m]?.map g else l[m]? := by
  rw [List.getElem?_modify]; split <;> cases l[m]? <;> rfl
theorem FI.show (h : FI S early P f F kk pre gv ap) (c0 : F.st s i = .listed () L) (c : early = false → F.Echoed P s L) (k : X) :
    FI S early P f (F.show i s L (S.φ k)) (put kk s (put (kk s) i k)) pre gv ap := by
  have e : ∀ s' j, (F.show i s L (S.φ k)).st s' j = if s' = s ∧ j = i then .shown () L else F.st s' j := st_to F i s _
  have m : ∀ n, (F.show i s L (S.φ k)).cs[n]? = if L i = n then F.cs[n]?.map fun c => (c.1, some (S.φ k)) else F.cs[n]? :=
    fun n => get_mod _ _ _ _
  have o := h.own s i (L i) (by rw [c0]; rfl)
  have lb : ∀ s' L', F.Labels s' L' → (F.show i s L (S.φ k)).Labels s' L' := fun s' L' a j hj => by
    rw [m, ← a j hj]; split
    · cases F.cs[L' j]? <;> rfl
    · rfl
  refine ⟨fun s' j a => ?_, fun s' j n a => ?_, fun s' j L a => ?_, fun j s' l a => ?_, fun z s' j L a b => ?_, fun n d a b => ?_⟩
  · rw [e] at a; split at a
    · next x => rw [x.1, x.2]; exact h.act _ _ (by rw [c0]; nofun)
    · exact h.act _ _ a
  · rw [e] at a ⊢; rw [m, put2]; split at a
    · next x => cases a; obtain ⟨rfl, rfl⟩ := x; simp only [and_self, if_true, o]; rfl
    · next x =>
      have := h.own _ _ _ a
      rw [if_neg x, if_neg x, if_neg fun (y : L i = n) => x (by rw [← y, o] at this; cases this; exact ⟨rfl, rfl⟩)]; exact this
  · rw [e] at a; split at a
    · next x => cases a; rw [x.1]; exact lb _ _ (h.lab s i _ (by rw [c0]; rfl))
    · exact lb _ _ (h.lab _ _ _ a)
  · obtain ⟨L', p, q⟩ := h.log j s' l a
    refine ⟨L', ?_, q⟩
    rw [e]; split
    · next x => rw [x.1, x.2, c0] at p; exact p
    · exact p
  · rw [e] at a b; split at a
    · next x => cases a; rw [x.1]; exact c z
    · next x => rw [if_neg x] at b; exact h.ech z _ _ _ a b
  · rw [m] at a; split at a
    · next x => subst x; rw [o] at a; cases a; rw [(h.act s i (by rw [c0]; nofun)).1] at b; cases b
    · exact h.adv n d a b
theorem FI.done (h : FI S early P f F kk pre gv ap) (c0 : F.st s i = .shown () L) :
    FI S early P f (F.to i s (.done L)) kk pre gv ap := by
  have e := st_to F i s (.done L)
  have e1 : ∀ s' j, ((F.to i s (.done L)).st s' j).lst = (F.st s' j).lst := fun s' j => by
    rw [e]; split
    · next x => rw [x.1, x.2, c0]; rfl
    · rfl
  have e2 : ∀ s' j, ((F.to i s (.done L)).st s' j).opn = (F.st s' j).opn := fun s' j => by
    rw [e]; split
    · next x => rw [x.1, x.2, c0]; rfl
    · rfl
  refine ⟨fun s' j a => ?_, fun s' j n a => ?_, fun s' j L a => h.lab s' j L (e1 s' j ▸ a), fun j s' l a => ?_,
    fun z s' j L a b => h.ech z s' j L (e1 s' j ▸ a) (e2 s' j ▸ b), h.adv⟩
  · rw [e] at a; split at a
    · next x => rw [x.1, x.2]; exact h.act _ _ (by rw [c0]; nofun)
    · exact h.act _ _ a
  · rw [e2]; refine h.own s' j n ?_
    rw [e] at a; split at a
    · next x => rw [x.1, x.2, c0]; rw [x.2] at a; exact a
    · exact a
  · rw [e1]; exact h.log j s' l a

theorem FI.genuine (h : FI S early P f F kk pre gv ap) (c : F.Echoed P s L) {j} (hj : j ∈ hon P s.2.1) :
    ∃ L', (F.st s j).lst = some L' ∧ s.2.1.map L' = s.2.1.map L :=
  h.log j s _ ((c j (hon_mem.1 hj).1).resolve_left (by rw [(hon_mem.1 hj).2]; nofun))
theorem FI.echoed (h : FI S early P f F kk pre gv ap) (c : F.Echoed P s L) : F.Genuine P s L := fun j hj => by
  obtain ⟨L', a, b⟩ := h.genuine c hj
  rw [Rnd.own_lst a, List.map_inj_left.1 b j (hon_mem.1 hj).1]

end Frm.Con
