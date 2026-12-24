import MoulinHelped.Proof.CallJoinLen
import MoulinHelped.Proof.CallWireFrame
import MoulinHelped.Proof.GatePlan
noncomputable section
namespace MoulinHelped.ByteBlame.Road.Gate
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Linking MoulinHelped.Linking.Keep MoulinHelped.Linking.Mch
variable {G : Setup} {k : Kit G} {I : Wires G → Prop} {l : Link G}

def Fills (I : Wires G → Prop) (c : ℕ) (l : Link G) : Prop :=
  ∀ s l', l'.party = l.party ∧ (l'.task = l.task ∨ l'.task = l.task.afterCommit) → I s → I { s with links := s.links.set c l' }
theorem pres_put' {c} (h : Fills I c l) (x) : Pres (fun _ => True) I (l.put c x) := by
  cases x <;> first
    | exact pres_bind (pres_modify fun _ => h _ _ ⟨rfl, .inl rfl⟩) fun _ _ => pres_message _
    | exact pres_bind (pres_modify fun _ => h _ _ ⟨rfl, .inl rfl⟩) fun _ _ => pres_pure
theorem pres_keyed' (x s) : Pres (fun _ => True) I (l.keyed k x s) fun l' => l'.party = l.party ∧ l'.task = l.task := by
  unfold Link.keyed
  refine pres_ite ?_ ?_ <;> refine pres_bind (by first | exact pres_ret | exact pres_hash) fun _ _ => ?_
  all_goals exact pres_bind (pres_mapM _ fun _ => pres_bind pres_need fun _ _ => pres_map pres_sec) fun _ _ =>
    pres_bind (pres_mapM _ fun _ => pres_map pres_sec) fun _ _ => pres_pure ⟨rfl, rfl⟩
theorem pres_reply' {c} (h : Fills I c l) (r : ∀ s x, I s → I { s with stored := x }) (common own) :
    Pres (fun _ => True) I (l.reply k c common own) := by
  have put (l' : Link G) (e : l'.party = l.party ∧ l'.task = l.task) (a b d x) : Pres (fun _ => True) I ((after' l.task l' a b d).put c x) := by
    refine pres_put' (fun s l₁ u => h s l₁ ?_) x
    simp only [after'] at u
    split_ifs at u <;> simp_all [Task.after_after]
  have step (x s bad m) (l' : Link G) (e : l'.party = l.party ∧ l'.task = l.task) (u) : Pres (fun _ => True) I (stepping l.task c x s common bad m l' u) :=
    pres_bind (pres_owing _) fun _ ⟨_, _, _, w⟩ => w ▸ pres_bind pres_down fun _ _ => pres_bind (pres_down fun _ _ => trivial) fun _ _ =>
      pres_bind pres_down fun _ _ => pres_ite (pres_bind (pres_modify fun _ => r _ _) fun _ _ => put _ (by exact e) _ _ _ _) (put _ (by exact e) _ _ _ _)
  have audit (x s bad m rid) (l' : Link G) (e : l'.party = l.party ∧ l'.task = l.task) : Pres (fun _ => True) I (auditing l.task c x s common bad m rid l') :=
    pres_ite (pres_bind pres_down fun _ _ => step x s bad m l' e _) (pres_bind pres_pure fun _ _ => step x s bad m l' e _)
  have view (x s bad rid) : Pres (fun _ => True) I (viewing k c x s common bad l rid) :=
    pres_bind (P := fun _ => True) (pres_ite (pres_ite (pres_map pres_down) pres_ret) pres_ret) fun m _ => pres_bind pres_hash fun _ _ =>
    pres_ite (pres_bind (pres_keyed' x s) (audit x s bad m rid))
      (pres_bind (P := fun y : Link G => y.party = l.party ∧ y.task = l.task) (pres_pure ⟨rfl, rfl⟩) (audit x s bad m rid))
  have test (x s) : Pres (fun _ => True) I (testing k c x s common l) := pres_bind (pres_spoiled x) fun bad _ =>
    pres_ite (pres_bind pres_hash fun _ _ => view x s bad _) (pres_bind pres_pure fun _ _ => view x s bad _)
  rw [reply_eq]
  refine pres_bind pres_get fun s _ => pres_bind pres_need fun _ _ => pres_bind (pres_modify fun _ => h _ _ ⟨rfl, .inl rfl⟩) fun _ _ => ?_
  rcases l.cut common own with _ | x
  · exact pres_fail
  dsimp only [Option.elim]
  rcases x.listed l.party with _ | y
  exacts [test x s, pres_bind (pres_entry _ _) fun _ _ => pres_bind pres_need fun _ _ => test x s]
theorem pres_launch' {t s j parts v keys} (add : ∀ s (l : Link G), l.party = j ∧ l.task = t → I s → I { s with links := s.links ++ [l] })
    (h : ∀ l : Link G, l.party = j ∧ l.task = t → Fills I s.links.length l) : Pres (fun _ => True) I (launch k t s j parts v keys) := by
  unfold launch
  refine pres_bind pres_need fun _ _ => pres_bind pres_down fun c _ => pres_bind pres_down fun y _ => ?_
  split
  swap; · exact pres_fail
  refine pres_bind pres_sec fun _ _ => pres_bind (pres_mapM _ fun i => pres_bind pres_need fun _ _ => pres_bind pres_sec fun y _ => ?_) fun sent _ => ?_
  · split
    exacts [pres_pure, pres_fail]
  refine pres_ite (pres_bind pres_sec fun _ _ => ?_) ?_ <;>
  exact pres_bind pres_sec fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ =>
    pres_bind (pres_modify fun _ => add _ _ ⟨rfl, rfl⟩) fun _ _ => pres_put' (h _ ⟨rfl, rfl⟩) _
theorem opening_rule' (s : Wires G) {j data} (Φ Ψ : W G Bytes → Prop) (got : ∀ f : Wires G → W G Bytes, Φ (f s) → Ψ (get >>= f))
    (fail : Φ failure) (need : ∀ p q, Φ q → Φ (need' p >>= fun _ => q)) (hash : ∀ key f, (∀ y, Φ (f y)) → Φ (keyHash key >>= f))
    (go : ∀ parts v t keys, decodeParts data = some parts → ((t matches .batch ..) → ∃ v c r, (c = 2 ∨ c = 4) ∧ decodeParts data = some (v :: [c] :: r)) → Φ (launch k t s j parts v keys)) :
    Ψ (startRun k j data) := by
  unfold startRun
  refine got _ ?_
  split
  swap; · exact fail
  rename_i v kind _ _ _ _ _ e
  extract_lets home points jp
  have u (x : Task G × (Party G → ℕ)) (w : (x.1 matches .batch ..) → kind.val = 2 ∨ kind.val = 4) : Φ (pure x >>= jp) := by
    refine (congrArg Φ ?_).mp (go _ v x.1 x.2 e fun b => ⟨_, _, _, (w b).imp Fin.ext Fin.ext, e⟩)
    refine congrArg (_ >>= ·) (funext fun _ => congrArg (_ >>= ·) (funext fun c => congrArg (_ >>= ·) (funext fun y => ?_)))
    cases y <;> rfl
  have n : Φ (failure >>= jp) := fail
  clear_value jp
  split
  swap; · exact fail
  dsimp only
  split
  · exact need _ _ (u _ nofun)
  · exact hash _ _ fun _ => need _ _ (u _ fun _ => .inl ‹_›)
  · exact hash _ _ fun _ => need _ _ (u _ fun _ => .inr ‹_›)
  · split
    exacts [hash _ _ fun _ => need _ _ (u _ nofun), n]
  · exact n
def New (T : List (Party G × Bool)) (e : Party G × Bool) : ByteMove G → Prop
  | .start j data => e.1 = j ∧ (e.2 → ∃ v c r, (c = 2 ∨ c = 4) ∧ decodeParts data = some (v :: [c] :: r))
  | .sign c _ => T[c]? = some e
  | _ => True
def Longer (x : ByteMove G) (T : List (Party G × Bool)) (s : Wires G) : Prop := T <+: tags s ∧ ∀ e ∈ (tags s)[T.length]?, New T e x
theorem longer_add {x T} (n : New T (l.party, l.task matches .batch ..) x) (s) (u : Longer x T s) : Longer x T { s with links := s.links ++ [l] } := by
  have e : tags { s with links := s.links ++ [l] } = tags s ++ [(l.party, l.task matches .batch ..)] := List.map_append
  refine ⟨e ▸ u.1.trans (List.prefix_append ..), fun y hy => ?_⟩
  rw [e] at hy
  rcases u.1.length_le.eq_or_lt with v | v
  · rw [v, Option.mem_def, List.getElem?_concat_length] at hy; cases hy; exact n
  · exact u.2 y ((List.getElem?_append_left v).symm.trans hy)
theorem longer_fills {x T c} (n : T[c]? = some (l.party, l.task matches .batch ..) ∨ c = T.length ∧ New T (l.party, l.task matches .batch ..) x) :
    Fills (Longer x T) c l := fun s l' a u => by
  have e : tags { s with links := s.links.set c l' } = (tags s).set c (l.party, l.task matches .batch ..) := by
    have b : (l'.task matches .batch ..) = (l.task matches .batch ..) := by
      rcases a.2 with e | e <;> rw [e]
      rcases l.task with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> rfl
    rw [← a.1, ← b]; exact List.map_set
  unfold Longer
  rw [e]
  obtain ⟨⟨R, p⟩, q⟩ := u
  rcases n with n | ⟨rfl, n⟩
  · obtain ⟨lt, n⟩ := List.getElem?_eq_some_iff.1 n
    have : (tags s).set c (l.party, l.task matches .batch ..) = tags s := by rw [← p, List.set_append_left _ _ lt, ← n, List.set_getElem_self]
    rw [this]; exact ⟨⟨R, p⟩, q⟩
  · refine ⟨by rw [← p, List.set_append_right _ _ le_rfl]; exact List.prefix_append .., fun y hy => ?_⟩
    rw [Option.mem_def, List.getElem?_set] at hy
    split_ifs at hy
    exacts [by cases hy; exact n, absurd rfl ‹_›]
theorem walk_tags (x : ByteMove G) (s : Wires G) : Walk (fun v => ∀ a, touch v a → True) (fun y => Longer x (tags s) y.2) (s.answer k x) := by
  have i : Longer x (tags s) s := ⟨List.prefix_rfl, by simp⟩
  have out {p : W G Bytes} (h : Pres (fun _ => True) (Longer x (tags s)) p) :
      Walk (fun v => ∀ a, touch v a → True) (fun y => Longer x (tags s) y.2) (p s) := bind_pure (p s) ▸ (h s i).bind fun _ u => u.1
  have len : s.links.length = (tags s).length := (List.length_map _).symm
  have at' {c : ℕ} {l : Link G} (e : s.links[c]? = some l) : (tags s)[c]? = some (l.party, l.task matches .batch ..) := by rw [tags, List.getElem?_map, e]; rfl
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
  · exact opening_rule' s (Pres _ (Longer _ (tags s))) (fun q => Walk _ _ (q s)) (fun f h => out (p := f s) h) pres_fail
      (fun _ _ h => pres_bind pres_need fun _ _ => h) (fun key _ h => pres_bind (pres_keyHash key) fun y _ => h y)
      fun _ _ _ _ _ w => pres_launch' (fun s' l e => longer_add (by exact ⟨e.1, e.2 ▸ w⟩) s') fun l e =>
        longer_fills (.inr ⟨len, by exact ⟨e.1, e.2 ▸ w⟩⟩)
  · show Walk _ _ ((match s.links[c]? with | some l => l.reply k c common own | _ => failure : W G Bytes) s)
    rcases e : s.links[c]? with _ | l
    exacts [i, out (pres_reply' (longer_fills (.inl (at' e))) (fun _ _ u => u) _ _)]
  · show Walk _ _ ((match s.links[c]? with
      | some l => need' l.isOpen >>= fun _ => modify (fun s => { s with links := s.links.set c { l with isOpen := false } }) >>= fun _ =>
          down (.abort l) >>= fun y => match y with | some y => pure y | _ => failure
      | _ => failure : W G Bytes) s)
    rcases e : s.links[c]? with _ | l
    · exact i
    refine out (pres_bind pres_need fun _ _ => pres_bind (pres_modify fun _ => longer_fills (.inl (at' e)) _ _ ⟨rfl, .inl rfl⟩) fun _ _ =>
      pres_bind (pres_down fun _ _ => trivial) fun y _ => ?_)
    cases y
    exacts [pres_fail, pres_pure]
  · rw [Wires.answer, act]
    refine (show ∀ f : Wires G → W G Bytes, Walk _ _ (f s s) → Walk _ _ ((get >>= f) s) from fun _ h => h) _ (out ?_)
    split
    swap; · exact pres_fail
    rename_i l e
    split
    swap; · exact pres_fail
    refine pres_bind pres_need fun _ _ => pres_bind pres_down fun _ _ => pres_bind pres_hash fun _ _ => ?_
    dsimp only
    refine pres_ite ?_ ?_ <;> refine pres_bind (pres_down fun _ _ => trivial) fun y _ => ?_ <;> split <;>
      first
      | exact pres_fail
      | exact pres_bind (pres_set (longer_add (by exact (at' e :)) _ i)) fun _ _ => pres_put' (longer_fills (.inr ⟨len, by exact (at' e :)⟩)) _
  · exact out (pres_bind pres_sec fun _ _ => pres_pure)
  · refine out (pres_bind pres_get fun s' _ => ?_)
    split
    swap; · exact pres_fail
    exact pres_bind pres_need fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ => pres_pure
theorem tags_hold : Tags := fun G k g x z y z' h => by
  obtain ⟨⟨R, p⟩, q⟩ := (path_keep (fun _ => True) (walk_tags x z.1) (fun _ _ _ _ _ _ _ => trivial) trivial h).1
  have len : (tags z.1).length + R.length = bump x y (tags z.1).length := by
    rw [← List.length_append, p]; simpa only [tags, List.length_map] using makes_len h
  have same (e : R.length = 0) : tags z'.1 = tags z.1 := by rw [← p, List.length_eq_zero_iff.1 e, List.append_nil]
  have one (e : R.length = 1) : ∃ a, New (tags z.1) a x ∧ tags z'.1 = tags z.1 ++ [a] := by
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 e
    exact ⟨a, q a (p ▸ List.getElem?_concat_length), p.symm⟩
  cases x
  case start | sign =>
    rcases y with _ | y
    · exact .inl ⟨rfl, same (by simpa [bump] using len)⟩
    · obtain ⟨⟨j, b⟩, u, v⟩ := one (by simpa [bump] using len)
      first | exact .inr ⟨rfl, b, u.1 ▸ v, u.2⟩ | exact .inr ⟨rfl, _, u, v⟩
  all_goals exact same (by simpa [bump] using len)
end MoulinHelped.ByteBlame.Road.Gate
