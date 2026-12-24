import MoulinHelped.Proof.CallWireBare
import MoulinHelped.Proof.CallWireParts
import MoulinHelped.Proof.CallWireRun
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β ι : Type} {k : Kit G} {g : Fix'} {hit : ℕ ⊕ ℕ → Prop} {I : Wires G → Prop} {l : Link G}

def touch : Vault G → ℕ ⊕ ℕ → Prop | .step l .., p | .abort l, p => p = l.runBelow | .sign e .., p | .fastSign _ e .., p => p = .inr e | _, _ => False
theorem step_spares (ok : k.Ok) {x σ y σ'} (h : Step k g x σ y σ') : Spares (touch x) σ.1.1 σ'.1.1 := by
  have d := (h.does ok).1
  have same (e : σ'.1.1 = σ.1.1) : Spares (touch x) σ.1.1 σ'.1.1 := e ▸ .refl
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩ | ⟨l, c, ts, msg⟩ | ⟨c, r⟩ | l
  exacts [same (congrArg (·.1) d), same (congrArg (·.1) d.1), same (congrArg (·.1) d.1), start_spares d.2, wave_spares d.2, by
    have := d.2; show Spares (· = l.runBelow) _ _; rcases e : l.runBelow with e' | e' <;> rw [e] at this
    · exact let ⟨_, _, _, u⟩ := this; reply_spares u
    · split_ifs at this
      exacts [let ⟨_, u⟩ := this; onward_spares u, next_spares this], by
    have := d.2; show Spares (· = l.runBelow) _ _; rcases e : l.runBelow with e' | e' <;> rw [e] at this
    exacts [let ⟨_, u, _⟩ := this; stop_spares u, (show σ'.1.1 = σ.1.1 from this.1) ▸ .refl], same (congrArg (·.1) d), same d.1,
    let ⟨_, u⟩ := d.2; brief_spares u, same (congrArg (·.1) d), same (congrArg (·.1) d)]

theorem Walk.bind {ok} {P : α → Prop} {Q : β → Prop} {p : Prog (Vault G) Vault.Reply α} {f} (h : Walk ok P p)
    (u : ∀ a, P a → Walk ok Q (f a)) : Walk ok Q (p.bind f) := by
  induction p with
  | ret a => exact u a h
  | draw q f ih => exact fun a => ih a (h a)
  | ask x f ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
variable (hit I) in
def Pres (p : W G β) (R : β → Prop := fun _ => True) : Prop :=
  ∀ s, I s → Walk (fun x => ∀ a, touch x a → hit a) (fun y : Option β × Wires G => I y.2 ∧ ∀ b ∈ y.1, R b) (p s)
variable {P : α → Prop} {R : β → Prop}
theorem pres_pure {b : β} (h : R b := by trivial) : Pres hit I (pure b) R := fun _ i => ⟨i, fun _ e => by cases e; exact h⟩
theorem pres_ret {b : β} : Pres hit I (pure b) := pres_pure
theorem pres_fail : Pres hit I (failure : W G β) R := fun _ i => ⟨i, nofun⟩
theorem pres_bind {p : W G α} {f : α → W G β} (h : Pres hit I p P) (u : ∀ a, P a → Pres hit I (f a) R) : Pres hit I (p >>= f) R :=
  fun s i => (h s i).bind fun ⟨a, s'⟩ r => by
    rcases a with _ | a
    exacts [⟨r.1, nofun⟩, u a (r.2 a rfl) s' r.1]
theorem pres_map {p : W G α} {f : α → β} (h : Pres hit I p P) : Pres hit I (f <$> p) :=
  pres_bind (f := fun a => pure (f a)) h fun _ _ => pres_pure
theorem pres_down {x : Vault G} (h : ∀ a, touch x a → hit a := by exact fun _ => False.elim) : Pres hit I (down x) := fun _ i => ⟨h, fun _ => ⟨i, fun _ _ => trivial⟩⟩
theorem pres_sec {x ok} : Pres hit I (down (.sec x ok)) := pres_down fun _ => False.elim
theorem pres_get : Pres hit I (get : W G _) I := fun _ i => ⟨i, fun _ e => by cases e; exact i⟩
theorem pres_set {s} (h : I s) : Pres hit I (set s : W G _) := fun _ _ => ⟨h, fun _ _ => trivial⟩
theorem pres_modify {u : Wires G → Wires G} (h : ∀ s, I s → I (u s)) : Pres hit I (modify u : W G _) := fun s i => ⟨h s i, fun _ _ => trivial⟩
theorem pres_need {p : Prop} : Pres hit I (need' p) := by unfold need'; split_ifs; exacts [pres_pure, pres_fail]
theorem pres_ite {c : Prop} [Decidable c] {p q : W G β} (h : Pres hit I p R) (h' : Pres hit I q R) : Pres hit I (if c then p else q) R := by
  split_ifs <;> assumption
theorem pres_mapM {f : ι → W G α} (L : List ι) (h : ∀ i, Pres hit I (f i)) : Pres hit I (L.mapM f) := by
  induction L with
  | nil => exact pres_pure
  | cons i L ih => rw [List.mapM_cons]; exact pres_bind (h i) fun _ _ => pres_bind ih fun _ _ => pres_pure
theorem pres_filterM {f : ι → W G Bool} (L : List ι) (h : ∀ i, Pres hit I (f i)) : Pres hit I (L.filterM f) := by
  suffices u : ∀ acc, Pres hit I (List.filterAuxM f L acc) by unfold List.filterM; exact pres_bind (u []) fun _ _ => pres_pure
  induction L with
  | nil => exact fun _ => pres_pure
  | cons i L ih => exact fun acc => by rw [List.filterAuxM]; exact pres_bind (h i) fun _ _ => ih _
theorem pres_hash {w p} : Pres hit I (Hash w p) := pres_down
theorem pres_entry (b f) : Pres hit I (l.entry b f) := by
  cases f <;> try exact pres_ret
  simp only [Link.entry]; split
  exacts [pres_map (pres_mapM _ fun _ => pres_sec), pres_map (pres_mapM _ fun _ => pres_sec), pres_down fun _ => False.elim]
theorem pres_message (b) : Pres hit I (l.message b) := pres_map (pres_mapM _ fun f => pres_bind (pres_entry b f) fun x _ => by
  cases f <;> first | exact pres_ret | exact pres_map (pres_mapM _ fun _ => pres_sec))
theorem pres_put {c} (h : ∀ s l, I s → I { s with links := s.links.set c l }) (x) : Pres hit I (l.put c x) := by
  cases x <;> first | exact pres_bind (pres_modify fun _ => h _ _) fun _ _ => pres_message _ | exact pres_bind (pres_modify fun _ => h _ _) fun _ _ => pres_pure
theorem pres_spoiled (x) : Pres hit I (l.spoiled x) := pres_map (pres_filterM _ fun ⟨⟨f, _⟩, _⟩ => by
  cases f <;> first | exact pres_ret | exact pres_map pres_sec)
theorem pres_keyed (x s) : Pres hit I (l.keyed k x s) fun l' => l'.runBelow = l.runBelow := by
  unfold Link.keyed
  refine pres_ite ?_ ?_ <;> refine pres_bind (by first | exact pres_ret | exact pres_hash) fun _ _ => ?_
  all_goals exact pres_bind (pres_mapM _ fun _ => pres_bind pres_need fun _ _ => pres_map pres_sec) fun _ _ =>
    pres_bind (pres_mapM _ fun _ => pres_map pres_sec) fun _ _ => pres_pure rfl
theorem pres_owing (r) : Pres hit I (l.owing r) fun l' => ∃ a b c, l' = { l with ctx := a, owed := b, extra := c } := by
  unfold Link.owing; split_ifs
  · exact pres_bind pres_hash fun _ _ => pres_bind (f := fun a => pure _) pres_down fun _ _ => pres_pure ⟨_, _, _, rfl⟩
  · exact pres_pure ⟨_, _, _, rfl⟩
  · exact pres_bind (f := fun a => pure _) pres_down fun _ _ => pres_pure ⟨_, _, _, rfl⟩
  · exact pres_pure ⟨_, _, _, rfl⟩
theorem pres_reply {c} (h : ∀ s l, I s → I { s with links := s.links.set c l }) (r : ∀ s x, I s → I { s with stored := x }) (a : hit l.runBelow)
    (common own) : Pres hit I (l.reply k c common own) := by
  have step (x s bad m) (l' : Link G) (e : l'.runBelow = l.runBelow) (u) : Pres hit I (stepping l.task c x s common bad m l' u) :=
    pres_bind (pres_owing _) fun _ ⟨_, _, _, w⟩ => w ▸
      pres_bind pres_down fun _ _ => pres_bind (pres_down fun p v => by rw [show p = l'.runBelow from v, e]; exact a) fun _ _ =>
      pres_bind pres_down fun _ _ => pres_ite (pres_bind (pres_modify fun _ => r _ _) fun _ _ => pres_put h _) (pres_put h _)
  have audit (x s bad m rid) (l' : Link G) (e : l'.runBelow = l.runBelow) : Pres hit I (auditing l.task c x s common bad m rid l') :=
    pres_ite (pres_bind pres_down fun _ _ => step x s bad m l' e _) (pres_bind pres_pure fun _ _ => step x s bad m l' e _)
  have view (x s bad rid) : Pres hit I (viewing k c x s common bad l rid) :=
    pres_bind (P := fun _ => True) (pres_ite (pres_ite (pres_map pres_down) pres_ret) pres_ret) fun m _ => pres_bind pres_hash fun _ _ =>
    pres_ite (pres_bind (pres_keyed x s) (audit x s bad m rid)) (pres_bind (P := fun y : Link G => y.runBelow = l.runBelow) (pres_pure rfl) (audit x s bad m rid))
  have test (x s) : Pres hit I (testing k c x s common l) := pres_bind (pres_spoiled x) fun bad _ =>
    pres_ite (pres_bind pres_hash fun _ _ => view x s bad _) (pres_bind pres_pure fun _ _ => view x s bad _)
  rw [reply_eq]
  refine pres_bind pres_get fun s _ => pres_bind pres_need fun _ _ => pres_bind (pres_modify fun _ => h _ _) fun _ _ => ?_
  rcases l.cut common own with _ | x
  · exact pres_fail
  dsimp only [Option.elim]
  rcases x.listed l.party with _ | y
  exacts [test x s, pres_bind (pres_entry _ _) fun _ _ => pres_bind pres_need fun _ _ => test x s]
theorem pres_keyHash (key) : Pres hit I (keyHash key) := pres_bind pres_down fun _ _ => pres_bind pres_hash fun _ _ => pres_hash
theorem pres_launch {t s j parts v keys} (add : ∀ s l, I s → I { s with links := s.links ++ [l] })
    (h : ∀ s' l, I s' → I { s' with links := s'.links.set s.links.length l }) : Pres hit I (launch k t s j parts v keys) := by
  unfold launch
  refine pres_bind pres_need fun _ _ => pres_bind pres_down fun c _ => pres_bind pres_down fun y _ => ?_
  split
  swap; · exact pres_fail
  refine pres_bind pres_sec fun _ _ => pres_bind (pres_mapM _ fun i => pres_bind pres_need fun _ _ => pres_bind pres_sec fun y _ => ?_) fun sent _ => ?_
  · split
    exacts [pres_pure, pres_fail]
  refine pres_ite (pres_bind pres_sec fun _ _ => ?_) ?_ <;>
  exact pres_bind pres_sec fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ => pres_bind (pres_modify fun _ => add _ _) fun _ _ =>
    pres_put h _
def Kept' (x : ByteMove G) (s₀ s : Wires G) : Prop :=
  s₀.links.length ≤ s.links.length ∧ ∀ c < s₀.links.length, ¬ Holds [c] x → s.links[c]? = s₀.links[c]?
theorem walk_answer (x : ByteMove G) (s : Wires G) : Walk (fun v => ∀ a, touch v a → ∃ c l, Holds [c] x ∧ s.links[c]? = some l ∧ l.runBelow = a)
    (fun y => Kept' x s y.2) (s.answer k x) := by
  have i : Kept' x s s := ⟨le_rfl, fun _ _ _ => rfl⟩
  have add (s' l) (u : Kept' x s s') : Kept' x s { s' with links := s'.links ++ [l] } :=
    ⟨u.1.trans (by simp), fun c m n => (List.getElem?_append_left (m.trans_le u.1)).trans (u.2 c m n)⟩
  have put {c} (e : Holds [c] x ∨ s.links.length ≤ c) (s' l) (u : Kept' x s s') : Kept' x s { s' with links := s'.links.set c l } :=
    ⟨u.1.trans (by simp), fun c' m n => (List.getElem?_set_ne fun v => by subst v; exact e.elim n m.not_ge).trans (u.2 c' m n)⟩
  have out {p : W G Bytes} (h : Pres (fun a => ∃ c l, Holds [c] x ∧ s.links[c]? = some l ∧ l.runBelow = a) (Kept' x s) p) :
      Walk (fun v => ∀ a, touch v a → ∃ c l, Holds [c] x ∧ s.links[c]? = some l ∧ l.runBelow = a) (fun y => Kept' x s y.2) (p s) :=
    bind_pure (p s) ▸ (h s i).bind fun _ u => u.1
  rcases x with z | f | ⟨ρ, data⟩ | ⟨h, ct, y, a, b, lo, hi⟩ | ⟨j, data⟩ | ⟨c, common, own⟩ | c | ⟨c, data⟩ | ⟨y, n⟩ | ⟨c, o⟩
  · exact ⟨nofun, fun _ => i⟩
  · rcases f with f | ⟨w, y⟩ | ⟨a, b, c⟩
    · exact ⟨nofun, fun _ => i⟩
    · refine ⟨nofun, fun z => ?_⟩
      dsimp only; split_ifs
      exacts [⟨nofun, fun _ => i⟩, i]
    · exact ⟨nofun, fun _ => i⟩
  · exact out (pres_bind pres_get fun s' u => pres_bind pres_hash fun _ _ => pres_bind pres_need fun _ _ =>
      pres_bind (pres_set u) fun _ _ => pres_pure)
  · refine out (pres_bind pres_get fun s' u => pres_bind (P := fun _ => True) ?_ fun _ _ => pres_bind pres_need fun _ _ =>
      pres_bind (pres_set u) fun _ _ => pres_sec)
    cases y <;> exact pres_hash
  · exact opening_rule k s (Pres _ (Kept' _ s)) (fun q => Walk _ _ (q s)) (fun f h => out (p := f s) h) pres_fail
      (fun _ _ h => pres_bind pres_need fun _ _ => h) (fun key _ h => pres_bind (pres_keyHash key) fun y _ => h y)
      fun _ _ _ _ _ => pres_launch add (put (.inr le_rfl))
  · show Walk _ _ ((match s.links[c]? with | some l => l.reply k c common own | _ => failure : W G Bytes) s)
    rcases e : s.links[c]? with _ | l
    exacts [i, out (pres_reply (put (.inl (by simp [Holds]))) (fun _ _ u => u) ⟨c, l, by simp [Holds], e, rfl⟩ _ _)]
  · show Walk _ _ ((match s.links[c]? with
      | some l => need' l.isOpen >>= fun _ => modify (fun s => { s with links := s.links.set c { l with isOpen := false } }) >>= fun _ =>
          down (.abort l) >>= fun y => match y with | some y => pure y | _ => failure
      | _ => failure : W G Bytes) s)
    rcases e : s.links[c]? with _ | l
    · exact i
    refine out (pres_bind pres_need fun _ _ => pres_bind (pres_modify fun _ => put (.inl (by simp [Holds])) _ _) fun _ _ =>
      pres_bind (pres_down fun a v => ⟨c, l, by simp [Holds], e, v.symm⟩) fun y _ => ?_)
    cases y
    exacts [pres_fail, pres_pure]
  · rw [Wires.answer, act]
    refine (show ∀ f : Wires G → W G Bytes, Walk _ _ (f s s) → Walk _ _ ((get >>= f) s) from fun _ h => h) _ (out ?_)
    split
    swap; · exact pres_fail
    rename_i l e
    split
    swap; · exact pres_fail
    rename_i e' u
    have at' (a : ℕ ⊕ ℕ) (v : a = .inr e') : ∃ (c' : ℕ) (l' : Link G), Holds [c'] (ByteMove.sign (G := G) c data) ∧ s.links[c']? = some l' ∧
        l'.runBelow = a :=
      ⟨c, l, by simp [Holds], e, (Prod.mk.inj u).2.trans v.symm⟩
    refine pres_bind pres_need fun _ _ => pres_bind pres_down fun _ _ => pres_bind pres_hash fun _ _ =>
      pres_ite (pres_bind (pres_down at') fun y _ => ?_) (pres_bind (pres_down at') fun y _ => ?_) <;>
    · dsimp only; split
      exacts [pres_bind (pres_set (add _ _ i)) fun _ _ => pres_put (put (.inr le_rfl)) _, pres_fail]
  · exact out (pres_bind pres_sec fun _ _ => pres_pure)
  · refine out (pres_bind pres_get fun s' _ => ?_)
    split
    swap; · exact pres_fail
    exact pres_bind pres_need fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ => pres_pure
theorem frames_of (shut : ShutStep) : Frames := fun G k g ok law x z y z' h m => by
  obtain ⟨u, -, v, w, r⟩ := path_keep (fun σ => Clean (sh σ) ∧ Later g (sh z.2) (sh σ) ∧ (lg z.2).hashes ⊆ (lg σ).hashes ∧
      Spares (fun a => ∃ c l, Holds [c] x ∧ z.1.links[c]? = some l ∧ l.runBelow = a) z.2.1.1 σ.1.1) (walk_answer x z.1)
    (fun v σ y σ' o i u => let s := shut G k g ok law v σ y σ' u i.1
      ⟨s.1, i.2.1.trans s.2, List.Subset.trans i.2.2.1 (low_grows k g (u.does ok)).1, i.2.2.2.trans ((step_spares ok u).mono o)⟩)
    ⟨h.2.2, .refl _, fun _ m => m, .refl⟩ m
  refine ⟨⟨v, w, u.1, r.late.recs, fun a ma => ?_⟩, fun c n l e => ⟨(u.2 c (List.getElem?_eq_some_iff.1 e).1 n).trans e, ?_⟩⟩
  · obtain ⟨e, me⟩ := List.mem_iff_getElem?.1 ma
    obtain ⟨b, mb, b1, b2, b3, b4, -⟩ := r.late.runs e a me
    exact ⟨b, List.mem_of_getElem? mb, b1, b2, b3, b4⟩
  have off : ¬ ∃ c' l', Holds [c'] x ∧ z.1.links[c']? = some l' ∧ l'.runBelow = l.runBelow := fun ⟨c', l', a, b, d⟩ =>
    n (h.1.1.places c' c l' l b e d ▸ a)
  have R := (h.1.2 l (List.mem_of_getElem? e)).2
  rcases e' : l.runBelow with p | p <;> rw [e'] at R off
  · obtain ⟨a, ma, -⟩ := (h.1.1.made _ (List.mem_map_of_mem (f := fun l => stat (back l)) (List.mem_of_getElem? e))).1.run
    have ma' : (wd z.2).runs[p]? = some a := R.1 ▸ ma
    exact (r.early p a ma' off).trans ma'.symm
  · obtain ⟨a, ma, -⟩ := R
    obtain ⟨b, mb, -, -, -, -, b5⟩ := r.late.runs p a ma
    exact ⟨mb.trans ((congrArg some (b5 off)).trans ma.symm), r.late.waits p (List.getElem?_eq_some_iff.1 ma).1 off⟩
end MoulinHelped.ByteBlame.Road
