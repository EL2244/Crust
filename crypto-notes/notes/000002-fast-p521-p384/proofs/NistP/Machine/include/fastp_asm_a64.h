/* The assembler macros of the AArch64 texts that the proofs read; their first line includes this file. */
#if defined(__AARCH64EB__) || defined(__ILP32__)
#error "the assembly is for little-endian AArch64 with pointers of 64 bits"
#endif
#ifdef FASTP_TABLES_IN_TEXT
.set fastp_tables_in_text, 1
#endif
#ifdef FASTP_ONE_SECTION
.set fastp_one_section, 1
#endif
#ifdef FASTP_HIDE
.set fastp_hide, 1
#endif
#include "fastp_a64_elf.inc"
/* All functions begin with a landing pad (bti c), so the code is fit for branch target identification. */
.ifndef fastp_note_seen
.set fastp_note_seen, 1
.pushsection .note.gnu.property,"a",%note
.p2align 3
.long 4, 16, 5
.asciz "GNU"
.long 0xc0000000, 4, 1, 0
.popsection
.endif
