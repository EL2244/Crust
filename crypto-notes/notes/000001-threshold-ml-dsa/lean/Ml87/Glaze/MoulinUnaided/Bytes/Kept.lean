import Ml87.Glaze.MoulinUnaided.Bytes.Paths
-- A copy of `MoulinUnaided.Bytes.Kept`, cut to what is used here, with no constant changed.
/-! # A network that speaks in form leaves formed views -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Bytes
open Common Common.Channels Moulin.Engine Classical Function
variable {G : Setup} {F : Face G} {Γ : Suite G} {α β B : Type} (W : Writing G B)
attribute [local irreducible] ZMod

def Forms (s : Name G) : List (Common G) → Prop | [] => True | c :: l => W.Form s l.length c ∧ Forms s l
def Good (Γ : Suite G) : Input G (Digest G) (Name G) → Prop
  | .inl (_, i, j, d, _) => W.Named (nameOf d) ∧ Forms W (nameOf d) (Γ.marked i j d).2
  | .inr (s, _) => W.Named s
def PrimOk : Prim Γ → Prop
  | .tag e i j d x => Good W Γ (.inl (e, i, j, between i j d, x))
  | .test e j i d x _ => Good W Γ (.inl (e, j, i, between j i d, x))
  | .encrypt s .. | .receive s .. => W.Named s
  | _ => True
/-- The channel code over the views of the runs. -/
def Ok : Code F Γ α → List (Run G) → (α → List (Run G) → Prop) → Prop
  | .ret a, l, S => S a l
  | .draw _ k, l, S => ∀ b, Ok (k b) l S
  | .ask (.inl x) k, l, S => ∀ y l', Step x l y l' → Ok (k y) l' S
  | .ask (.inr x) k, l, S => PrimOk W x ∧ ∀ y, Ok (k y) l S
variable {W}
theorem ok_bind {p : Code F Γ α} {f : α → Code F Γ β} {l S} : Ok W (p.bind f) l S ↔ Ok W p l fun a l' => Ok W (f a) l' S := by
  induction p generalizing l with
  | ret a => rfl
  | draw d k ih => exact forall_congr' fun b => ih b
  | ask x k ih => cases x with
    | inl x => exact forall₃_congr fun y _ _ => ih y
    | inr x => exact and_congr_right fun _ => forall_congr' fun y => ih y
theorem Ok.mono {p : Code F Γ α} {l S S'} (h : Ok W p l S) (i : ∀ a l', S a l' → S' a l') : Ok W p l S' := by
  induction p generalizing l with
  | ret a => exact i a l h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x => exact fun y l' e => ih y (h y l' e)
    | inr x => exact ⟨h.1, fun y => ih y (h.2 y)⟩

section
variable {ρ : Rules G} {s : Crs G} {K : After F α}
def Asked (W : Writing G B) (Γ : Suite G) {Z : Type} : Z ⊕ Handle G × Input G (Digest G) (Name G) → Prop := Sum.elim (fun _ => True) (Good W Γ ·.2)
theorem safe_stream (k : Named Γ) (i j x) (h : Good W Γ x) : Safe (Good W Γ ·.2) (stream k i j x) fun _ => True := by
  unfold stream; split_ifs
  exacts [trivial, ⟨h, fun _ => trivial⟩]
theorem safe_primitives (x : Prim Γ) (z) (h : PrimOk W x) : Safe (Good W Γ ·.2) (primitives x z) fun _ => True := by
  cases x with
  | tag => exact safe_map.2 (safe_stream _ _ _ _ h)
  | test => exact safe_map.2 (safe_stream _ _ _ _ h)
  | encrypt => exact safe_map.2 (safe_stream _ _ _ _ h)
  | receive => exact safe_map.2 (Safe.mapM _ fun _ _ => safe_map.2 (safe_stream _ _ _ _ h))
  | toss => exact fun _ => trivial
  | key => trivial
theorem left {p : Prog K.Z K.V β} {S} (h : Safe (fun _ => True) p S) :
    Safe (Asked W Γ) (p.via (R' := Two K.V fun _ => Γ.Tag × Dealt) fun y => .ask (.inl y) .ret) S := h.via fun _ _ => ⟨trivial, fun _ => trivial⟩
theorem Ok.safe {p : Code F Γ β} {S} {z : (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan} (h : Ok W p z.1.1.runs S) :
    Safe (Asked W Γ) (p.serve (below ρ s K) z) fun r => S r.1 r.2.1.1.runs := by
  induction p generalizing z with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => cases x with
    | inl x =>
      refine safe_bind.2 (safe_map.2 (left ?_))
      exact ((all_parties (ρ := ρ) (s := s) x z.1.1).safe.serve (I := fun _ => True) (fun _ _ _ _ => safe_true _) trivial).mono fun r e =>
        ih r.1.1 (z := ((r.1.2, r.2), z.2)) (h _ _ e.1)
    | inr x =>
      refine safe_bind.2 (safe_map.2 (Safe.via (P := (Good W Γ ·.2)) ?_ fun y e => ⟨(e : Good W Γ y.2), fun _ => trivial⟩))
      exact (safe_primitives x z.2 h.1).mono fun r _ => ih r.1 (z := (z.1, r.2)) (h.2 _)
end

/-- The code asks only primitives on formed inputs. -/
def Quiet (W : Writing G B) (p : Code F Γ α) : Prop := ∀ l, Ok W p l fun _ l' => l' = l
theorem Quiet.andThen {p : Code F Γ α} {f : α → Code F Γ β} {l S} (h : Quiet W p) (g : ∀ a, Ok W (f a) l S) : Ok W (p >>= f) l S :=
  ok_bind.2 ((h l).mono fun a _ e => e ▸ g a)
theorem Quiet.bind {p : Code F Γ α} {f : α → Code F Γ β} (h : Quiet W p) (g : ∀ a, Quiet W (f a)) : Quiet W (p >>= f) :=
  fun l => h.andThen fun a => g a l
theorem Quiet.pure (a : α) : Quiet W (pure a : Code F Γ α) := fun _ => rfl
theorem Quiet.map {p : Code F Γ α} (f : α → β) (h : Quiet W p) : Quiet W (f <$> p) := h.bind fun _ => .pure _
theorem Quiet.prim {x : Prim Γ} (h : PrimOk W x) : Quiet W (prim (F := F) x) := fun _ => ⟨h, fun _ => rfl⟩
theorem Quiet.mapM {ι : Type} {f : ι → Code F Γ β} (h : ∀ x, Quiet W (f x)) : ∀ l : List ι, Quiet W (l.mapM f)
  | [] => .pure _
  | x :: l => by rw [List.mapM_cons]; exact (h x).bind fun _ => (Quiet.mapM h l).bind fun _ => .pure _
theorem Quiet.ite {c : Prop} [Decidable c] {p q : Code F Γ α} (h : Quiet W p) (g : Quiet W q) : Quiet W (if c then p else q) := by
  split_ifs; exacts [h, g]

/-- A view of a session that moves no key, in form. -/
structure View (W : Writing G B) (d : Digest G) : Prop where
  (stays : ∀ a b c e, d.1.kind ≠ .hand a b c e) (bare : d.2.map bare = d.2) (named : W.Named (nameOf d)) (forms : Forms W (nameOf d) d.2)
theorem fill_eq {t : Task G} (h : ∀ a b c e, t.kind ≠ .hand a b c e) : Γ.fill t = id := funext fun r => by
  unfold Suite.fill
  cases e : t.kind
  exacts [rfl, rfl, absurd e (h _ _ _ _)]
theorem near_eq {d : Digest G} (h : ∀ a b c e, d.1.kind ≠ .hand a b c e) : d.near = d := by
  unfold Digest.near
  cases e : d.1.kind
  exacts [rfl, rfl, absurd e (h _ _ _ _)]
theorem View.good {d : Digest G} (h : View W d) (e i j x) : Good W Γ (.inl (e, i, j, between i j d, x)) := by
  have b : between i j d = d := by
    unfold between; split_ifs
    exacts [by rw [h.bare], near_eq h.stays]
  have m : Γ.marked i j d = d := by
    unfold Suite.marked; split_ifs
    exacts [by rw [fill_eq h.stays, List.map_id, near_eq h.stays], rfl]
  rw [b, Good, m]
  exact ⟨h.named, h.forms⟩
theorem quiet_tested {d : Digest G} (h : View W d) (i e x tags) : Quiet W (tested (F := F) (Γ := Γ) i e d x tags) :=
  .map _ (.mapM (fun j => .prim (x := .test e j i d (x j) (tags j)) (h.good e j i (x j))) _)
theorem quiet_hear {d : Digest G} (h : View W d) (i r sum tags e) : Quiet W (hear (F := F) (Γ := Γ) i d r sum tags e) := by
  rcases e with _ | e
  · exact .pure _
  refine (quiet_tested h _ _ _ _).bind fun ok => .ite ?_ (.pure _)
  have k (v : Option (Value G)) : Quiet W (match v with
      | some v => if e = .one ∧ i ∈ d.1.new then prim (.receive (nameOf d) i sum) >>= fun y => pure (some (v, y)) else
          (pure 0 : Code F Γ Dealt) >>= fun y => pure (some (v, y))
      | _ => pure none : Code F Γ (Option (Value G × Dealt))) := by
    rcases v with _ | v
    exacts [.pure _, .ite ((Quiet.prim (x := .receive ..) h.named).bind fun _ => .pure _) (.pure _)]
  exact .ite ((Quiet.prim (x := .toss _) trivial).bind k) ((Quiet.pure _).bind k)
theorem quiet_emit {d : Digest G} (h : View W d) (i m) : Quiet W (emit (F := F) (Γ := Γ) i d m) := by
  unfold emit
  rcases m.echo with _ | e
  · exact .pure _
  have k (x : List ℕ) := (Quiet.mapM (F := F) (fun j => Quiet.prim (x := .tag e i j d x) (h.good e i j x)) (((d.1.old ∪ d.1.new).erase i).sort (· ≤ ·))).bind
    (f := fun tags => if e = .one ∧ i ∈ d.1.old then ((d.1.new.erase i).sort (· ≤ ·)).mapM (fun j => prim (.encrypt (nameOf d) i j (m.dealing j))) >>=
      fun y => pure (⟨m.body, x, tags, y⟩ : Message Γ) else (pure [] : Code F Γ _) >>= fun y => pure ⟨m.body, x, tags, y⟩)
    fun _ => .ite ((Quiet.mapM (fun j => Quiet.prim (x := .encrypt (nameOf d) i j (m.dealing j)) h.named) _).bind fun _ => .pure _) (.pure _)
  exact .ite ((Quiet.map _ (Quiet.prim (x := .toss _) trivial)).bind k) ((Quiet.pure _).bind k)

/-- What the network knows agrees with the desk and the runs, and each view is in form. -/
structure Inv (W : Writing G B) (τ : Told G) (w : Desk G) (l : List (Run G)) : Prop where
  tasks : τ.tasks = l.map (·.dg.1)
  nonces : τ.nonces = w.nonces
  fresh : ∀ c, l.length ≤ c → τ.nonces c = none ∧ τ.place c = 0
  listed : ∀ c a ns, l[c]? = some a → τ.nonces c = some ns → W.Named (a.dg.1, ns)
  runs : ∀ c a, l[c]? = some a → View W a.dg ∧ a.party ∈ a.dg.1.old ∧ (a.dg.2 ≠ [] → τ.nonces c = some (nameOf a.dg).2) ∧
    (a.wait ≠ none → τ.place c = a.dg.2.length)
theorem look {f : _ → Code F Γ β} {l S} (h : Ok W (f (l.map fun a => (a.party, a.dg, a.wait.bind (·.1)))) l S) : Ok W (op .look >>= f) l S :=
  fun _ _ e => by rw [e.1, e.2]; exact h
theorem nameOf_cons (t : Task G) (r : Common G) (l) : nameOf (t, r :: l) = if l = [] then (t, r.nonces) else nameOf (t, l) := by
  cases l <;> simp [nameOf, List.getLast?_cons_cons]
theorem ok_wire {L W₀ τ w l} (h : Inv W τ w l) (x : Move F Γ) (fits : τ.Fits W x) :
    Ok W (wire L W₀ x w) l fun r l' => Inv W (τ.after x r.1) r.2 l' := by
  cases x with
  | base x => exact fun _ _ e => e ▸ h
  | G x => exact ⟨trivial, fun _ => h⟩
  | key => exact ⟨trivial, fun _ => h⟩
  | start j t =>
    refine look ?_
    rcases w.matrices L W₀ t with _ | M
    · exact h
    dsimp only
    split_ifs
    swap; · exact h
    rintro y l' (⟨rfl, rfl⟩ | ⟨hy, hj, a, rfl, ha, rfl⟩)
    · exact h
    obtain ⟨m, rfl⟩ := Option.ne_none_iff_exists'.1 hy
    have split {c b} (e : (l ++ [a])[c]? = some b) : l[c]? = some b ∨ c = l.length ∧ b = a := by
      rcases lt_trichotomy c l.length with q | q | q
      · exact .inl (by rwa [List.getElem?_append_left q] at e)
      · exact .inr ⟨q, by simpa [q] using e.symm⟩
      · rw [List.getElem?_eq_none (by simp; omega)] at e; cases e
    refine ⟨by simp [Told.after, h.tasks, ha], h.nonces, fun c e => h.fresh c (by simp at e; omega), fun c b ns e n => ?_, fun c b e => ?_⟩
    · rcases split e with e | ⟨rfl, rfl⟩
      exacts [h.listed c b ns e n, nomatch (h.fresh _ le_rfl).1.symm.trans n]
    · rcases split e with e | ⟨rfl, rfl⟩
      · exact h.runs c b e
      · rw [ha]
        exact ⟨⟨fits.2.1, rfl, fits.2.2, trivial⟩, (Finset.mem_union.1 hj).elim id fun q => fits.1 q, fun q => absurd rfl q, fun _ => (h.fresh _ le_rfl).2⟩
  | begin c ns =>
    refine look ?_
    rw [List.getElem?_map]
    rcases ha : l[c]? with _ | a
    · exact h
    dsimp only [Option.map_some]
    split_ifs with q
    swap; · exact h
    refine (Quiet.map _ (.mapM (fun e => .ite (.map _ (.prim (x := .toss _) trivial)) (.pure _)) _)).andThen fun x => ?_
    have lt : c < l.length := (List.getElem?_eq_some_iff.1 ha).1
    refine ⟨h.tasks, congrArg (fun n : ℕ → Option (Party G → ℕ ⊕ ℕ) => update n c (some ns)) h.nonces, fun c' e => ?_, fun c' b ns' e n => ?_, fun c' b e => ?_⟩
    · exact ⟨(update_of_ne (by omega) ..).trans (h.fresh c' e).1, (h.fresh c' e).2⟩
    · by_cases u : c' = c
      · subst u
        obtain rfl : ns = ns' := by simpa [Told.after] using n
        exact fits _ (by simp [h.tasks, e])
      · exact h.listed c' b ns' e ((update_of_ne u ..).symm.trans n)
    · obtain ⟨a1, a2, a3, a4⟩ := h.runs c' b e
      refine ⟨a1, a2, fun n => ?_, a4⟩
      by_cases u : c' = c
      · subst u
        exact nomatch (h.nonces ▸ q.1 : τ.nonces c' = none).symm.trans (a3 n)
      · exact (update_of_ne u ..).trans (a3 n)
  | pass c v tags =>
    refine look ?_
    rw [List.getElem?_map]
    rcases ha : l[c]? with _ | a
    · exact h
    dsimp only [Option.map_some]
    split_ifs
    swap; · exact h
    refine (quiet_tested (h.runs c a ha).1 _ _ _ _).andThen fun ok => ?_
    split_ifs
    exacts [fun _ _ e => e ▸ h, h]
  | reply c r held sum tags =>
    refine look ?_
    rw [List.getElem?_map]
    rcases ha : l[c]? with _ | a
    · exact h
    dsimp only [Option.map_some]
    rcases hn : w.nonces c with _ | ns
    · exact h
    obtain ⟨v, old, first, place⟩ := h.runs c a ha
    dsimp only
    rw [if_pos old, fill_eq v.stays, id]
    generalize hr : bare { r with nonces := if a.dg.2 = [] then ns else r.nonces } = r'
    refine iteInduction (motive := fun p => Ok W p l _) (fun _ => ?_) fun _ => h
    refine (quiet_hear v _ _ _ _ _).andThen fun o => ?_
    rcases o with _ | ⟨val, y⟩
    · exact h
    have same (p : Prop) [Decidable p] (f : ℕ → ℕ × ℕ → Option Matrices) : (if p then a.dg.1.to.elim w fun n => { w with seeded := f n } else w).nonces = w.nonces := by
      split_ifs
      exacts [by cases a.dg.1.to <;> rfl, rfl]
    have keep (x) : Inv W τ x l ↔ x.nonces = w.nonces := ⟨fun i => i.nonces.symm.trans h.nonces, fun e => ⟨h.tasks, h.nonces.trans e.symm, h.fresh, h.listed, h.runs⟩⟩
    rintro o l' (⟨rfl, rfl⟩ | ⟨b, a', hb, hw', hp, hd, dead, rfl⟩)
    · exact (keep _).2 (same ..)
    obtain rfl : a = b := Option.some.inj (ha.symm.trans hb)
    have lt : c < l.length := (List.getElem?_eq_some_iff.1 ha).1
    have hn' : τ.nonces c = some ns := h.nonces ▸ hn
    have name : nameOf (a.dg.1, r' :: a.dg.2) = (a.dg.1, ns) := by
      rw [nameOf_cons]; split_ifs with q
      · rw [← hr, if_pos q]; rfl
      · exact Prod.ext rfl (Option.some.inj ((first q).symm.trans hn'))
    have v' : View W (a.dg.1, r' :: a.dg.2) := by
      refine ⟨v.stays, by rw [List.map_cons, v.bare, ← hr]; rfl, name ▸ h.listed c a ns ha hn', ?_, ?_⟩
      · have := fits a.dg.1 (by simp [h.tasks, ha]) ns hn'
        rw [place hw'] at this
        rw [name, ← hr]
        simpa only [List.length_eq_zero_iff] using this
      · by_cases q : a.dg.2 = []
        · rw [q]; trivial
        · rw [nameOf_cons, if_neg q]; exact v.forms
    have next (p : ℕ → ℕ) (x : Desk G) (hx : x.nonces = w.nonces) (e1 : ∀ c' ≠ c, p c' = τ.place c') (e2 : a'.wait ≠ none → p c = a.dg.2.length + 1) :
        Inv W { τ with place := p } x (l.set c a') := by
      have split {c' b} (e : (l.set c a')[c']? = some b) : c' ≠ c ∧ l[c']? = some b ∨ c' = c ∧ b = a' := by
        by_cases q : c' = c
        · exact .inr ⟨q, by simpa [q, lt] using e.symm⟩
        · exact .inl ⟨q, by rwa [List.getElem?_set_ne (Ne.symm q)] at e⟩
      refine ⟨?_, h.nonces.trans hx.symm, fun c' e => ?_, fun c' b ns' e n => ?_, fun c' b e => ?_⟩
      · rw [List.map_set, hd, h.tasks]
        refine List.ext_getElem? fun n => ?_
        by_cases q : c = n
        · subst q; simp [ha, lt, ← (List.getElem?_eq_some_iff.1 ha).2]
        · rw [List.getElem?_set_ne q]
      · rw [List.length_set] at e
        exact ⟨(h.fresh c' e).1, (e1 c' (by omega)).trans (h.fresh c' e).2⟩
      · rcases split e with ⟨_, e⟩ | ⟨rfl, rfl⟩
        exacts [h.listed c' b ns' e n, hd ▸ h.listed c' a ns' ha n]
      · rcases split e with ⟨q, e⟩ | ⟨rfl, rfl⟩
        · obtain ⟨a1, a2, a3, a4⟩ := h.runs c' b e
          exact ⟨a1, a2, a3, fun u => (e1 c' q).trans (a4 u)⟩
        · rw [hd, hp, name]
          exact ⟨v', old, fun _ => hn', e2⟩
    rcases o with _ | m
    · exact next τ.place _ (same ..) (fun _ _ => rfl) fun q => absurd (dead rfl) q
    refine (quiet_emit v' _ _).andThen fun m => next (update τ.place c (τ.place c + 1)) _ (same ..) (fun _ q => update_of_ne q ..) fun _ => ?_
    rw [update_self, place hw']
theorem ok_serve {L W₀} {A : Prog (Move F Γ) Move.Reply α} {τ w l} (sp : Speaks W A τ) (h : Inv W τ w l) :
    Ok W (A.serve (wire L W₀) w) l fun _ _ => True := by
  induction A generalizing τ w l with
  | ret a => trivial
  | draw d k ih => exact fun b => ih b (sp b) h
  | ask x k ih => exact ok_bind.2 ((ok_wire h x sp.1).mono fun r _ e => ih r.1 (sp.2 _) e)
/-- Each stream that the game reads has a formed input. -/
theorem safe_openFrom {ρ L w₀} {K : After F α} {A : Attacker F Γ α} (start : ∀ s, (w₀ s).nonces = fun _ => none) (sp : ∀ x, Speaks W (A x) .empty) :
    Safe (Asked W Γ) (openFrom ρ L w₀ K A) fun _ => True := by
  have d (p : M (Crs G)) : Safe (Asked W Γ) (draws p : Open K Γ (Crs G)) fun _ => True :=
    (safe_true (ofCoins p)).via fun x _ => by cases x; exacts [trivial, fun _ => trivial, fun _ => trivial]
  have c : Safe (Asked W Γ) (constants : Open K Γ (Crs G)) fun _ => True := by
    unfold constants
    generalize each 128 (fun _ => matrix) = ν
    generalize (crs : M (Crs G)) = p
    have := d p
    generalize (draws p : Open K Γ (Crs G)) = q at this
    exact (safe_bind (p := q)).2 (this.mono fun _ _ _ => True.intro)
  unfold openFrom
  generalize (constants : Open K Γ (Crs G)) = q at c
  refine (safe_bind (p := q)).2 (c.mono fun s _ => safe_bind.2 ((left (K := K) (safe_true K.init)).mono fun ⟨i, k⟩ _ => safe_bind.2 ?_))
  have := ok_serve (L := L) (W₀ := s.W) (sp (i, s)) (w := w₀ s) (l := []) ⟨rfl, (start s).symm, fun _ _ => ⟨rfl, rfl⟩, nofun, nofun⟩
  have o : Ok W (Prod.fst <$> (A (i, s)).serve (wire L s.W) (w₀ s)) [] fun _ _ => True := ok_bind.2 (this.mono fun _ _ _ => trivial)
  refine (Ok.safe (ρ := ρ) (s := s) (K := K) (z := ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _)) o).mono fun ⟨a, z⟩ _ => ?_
  exact safe_bind.2 ((left (K := K) (safe_true (K.last a z.1.2))).mono fun _ _ => trivial)
end MoulinUnaided.EngineWire.Bytes
