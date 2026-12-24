import Pingo.Game.Honest.Run

/-! # Pingo, an honest run: the names of the pool and of the contents are answers of the oracles, and the tapes stay -/
noncomputable section
namespace Pingo.Honest
open Classical Finset Function Common Common.Threshold
variable {Γ : Family} {α β ι : Type} {g : Table Γ} {C : Finset (Party Γ)} {J : Job Γ} {w w' : World Γ} {p : Public Γ.X}

theorem can_needs {v : ι → Option β} {z a : α} {k : (ι → β) → Net Γ α} (h : Can (netRel g C) (needs v z k) w a w') :
    a = z ∨ ∃ u, Can (netRel g C) (k u) w a w' := by
  unfold needs at h
  split_ifs at h
  exacts [.inr ⟨_, h⟩, .inl (can_pure.1 h).1]
/-- The digest is the answer at a point under the label pool, or content. -/
def IsPool (g : Table Γ) (v : Dig) : Prop := ∃ L l, v = g (.other (.digest (.pool L l)))
def IsContent (g : Table Γ) (v : Dig) : Prop := ∃ tr b mu cm s, v = g (.other (.digest (.content tr b mu cm s)))
def Made.Named (g : Table Γ) : Made Γ → Prop | .fault => True | .unfit pid _ => IsPool g pid | .ready x => IsPool g x.pid
def Tried.Named (g : Table Γ) : Tried Γ → Prop | .refused u .. => IsContent g u.ct | _ => True
theorem pool_named {y} (h : Can (netRel g C) J.pool w y w') : y.Named g := by
  rw [Job.pool] at h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨list, h⟩ := can_needs h; · trivial
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · trivial
  obtain ⟨_, _, -, h⟩ := can_bind.1 ((gives_oracle _).seq.1 h)
  obtain ⟨d, _, -, h⟩ := can_bind.1 h
  rcases e : d.bind id with _ | d <;> rw [e] at h
  · cases (can_pure.1 h).1; trivial
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · exact ⟨_, _, rfl⟩
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · trivial
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · trivial
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  cases (can_pure.1 h).1
  exact ⟨_, _, rfl⟩
theorem opening_named {x b o} (h : Can (netRel g C) (J.opening p x b) w o w') : ∀ u ∈ o, IsContent g u.ct := by
  rw [Job.opening] at h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · nofun
  obtain ⟨_, _, -, h⟩ := can_bind.1 ((gives_oracle _).seq.1 h)
  obtain ⟨_, _, -, h⟩ := can_bind.1 ((gives_oracle _).seq.1 h)
  obtain rfl | ⟨_, h⟩ := can_needs h; · nofun
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · nofun
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · nofun
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  cases (can_pure.1 h).1
  rintro _ ⟨⟩
  exact ⟨_, _, _, _, _, rfl⟩
theorem block_named {x b t} (h : Can (netRel g C) (J.block p x b) w t w') : t.Named g := by
  obtain ⟨o, _, c, h⟩ := can_bind.1 h
  rcases o with _ | u
  · cases (can_pure.1 h).1; trivial
  rw [Option.elim_some] at h
  rcases e : u.called x b with _ | y <;> rw [e] at h
  · cases (can_pure.1 h).1; trivial
  rw [Option.elim_some, Job.closing] at h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · exact opening_named c u rfl
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain rfl | ⟨_, h⟩ := can_needs h; · trivial
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  obtain ⟨_, _, -, h⟩ := can_bind.1 h
  cases (can_pure.1 h).1; trivial
theorem blocks_named {x l r} (h : Can (netRel g C) (J.blocks p x l) w r w') : ∀ t ∈ r, t.2.Named g := by
  induction l generalizing w r with
  | nil => cases (can_pure.1 h).1; nofun
  | cons b l ih =>
    obtain ⟨t, _, c, h⟩ := can_bind.1 h
    split_ifs at h
    · cases (can_pure.1 h).1; simpa using block_named c
    · obtain ⟨_, h', rfl⟩ := can_map.1 h
      exact List.forall_mem_cons.2 ⟨block_named c, ih h'⟩
theorem run_named {r} (h : r ∈ (fixed g (J.run C)).support) : r.1.1.made.Named g ∧ ∀ t ∈ r.1.1.tried, t.2.Named g := by
  obtain ⟨_, _, -, _, _, _, h, -⟩ := can_world h
  obtain ⟨y, _, c, h⟩ := can_bind.1 h
  cases y with
  | ready x =>
    obtain ⟨_, _, -, h⟩ := can_bind.1 h
    obtain ⟨_, h, e⟩ := can_map.1 h
    rw [e]; exact ⟨pool_named c, blocks_named h⟩
  | _ => rw [(can_pure.1 h).1]; exact ⟨pool_named c, nofun⟩
/-- A digest that is an answer at each table that extends `t` stands in `t`. -/
theorem in_table {t : Tab (Ora.Ans (Γ := Γ))} {v : Dig} {S : Point Γ → Prop} (g : Table Γ)
    (h : ∀ g : Table Γ, (∀ z u, t z = some u → g z = u) → ∃ y, S y ∧ v = g (.other (.digest y))) :
    ∃ y, S y ∧ t (.other (.digest y)) = some v := by
  obtain ⟨v', n⟩ := exists_ne v
  let g' : Table Γ := fun | .other (.digest _) => v' | z => g z
  obtain ⟨y, s, e⟩ := h (fun z => (t z).getD (g' z)) fun z u e => by simp [e]
  refine ⟨y, s, ?_⟩
  rcases k : t (.other (.digest y)) with _ | u <;> simp only [k] at e
  exacts [absurd e.symm n, congrArg some e.symm]

theorem tapes_stay {A : Net Γ α} {c : Config (scheme Γ)} {r} (h : Can (fix g) (A.serve (static Γ).answer c) () r ()) :
    r.2.shared.tapes = c.shared.tapes := by
  have one bad who (x : Ask Γ) (z : Ideal Γ) : (z.answer bad who x).2.tapes = z.tapes := by
    cases x <;> simp only [Ideal.answer]
    split_ifs <;> rfl
  refine (can_serve.1 (show Can _ _ _ (r.1, r.2) _ from h)).keeps (I := fun u => u.1.shared.tapes = c.shared.tapes)
    (fun x s y t e k => Eq.trans ?_ e) rfl
  cases x with
  | oracle z => obtain ⟨_, -, e⟩ := can_map.1 k; rw [(Prod.mk.inj e).2]
  | corrupt i => have e := (can_pure.1 k).1; split_ifs at e <;> rw [(Prod.mk.inj e).2]
  | ideal who a =>
    rw [Model.answer] at k
    split_ifs at k
    · obtain ⟨_, k, e⟩ := can_map.1 k
      rw [(Prod.mk.inj e).2, (can_pure.1 k).1]; exact one ..
    · rw [(Prod.mk.inj (can_pure.1 k).1).2]
  | step i n y =>
    rw [Model.answer] at k
    split_ifs at k
    · obtain ⟨_, -, k⟩ := can_draw.1 k
      obtain ⟨⟨⟨y, q⟩, z⟩, _, k, e⟩ := can_bind.1 k
      rw [(Prod.mk.inj (can_pure.1 e).1).2]
      refine (can_link k).keeps (I := fun u => u.tapes = s.1.shared.tapes) (fun x u y u' e k => Eq.trans ?_ e) rfl
      cases x with
      | inl o => rw [k.2]
      | inr a => rw [show u' = _ from congrArg Prod.snd k]; exact one ..
    · rw [(Prod.mk.inj (can_pure.1 k).1).2]
end Pingo.Honest
