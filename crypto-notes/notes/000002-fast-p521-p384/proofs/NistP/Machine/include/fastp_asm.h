/* The assembler macros of the x86-64 texts that the proofs read; their first line includes this file. */
#ifdef __ILP32__
#error "the assembly is for pointers of 64 bits"
#endif
#ifdef FASTP_TABLES_IN_TEXT /* for builds that want code and constants in one section */
.set fastp_tables_in_text, 1
#endif
#ifdef FASTP_ONE_SECTION /* .text and .rodata in place of a section for each function */
.set fastp_one_section, 1
#endif
#ifdef FASTP_HIDE /* the public functions are not exported from a shared library */
.set fastp_hide, 1
#endif
#include "fastp_elf.inc"
/* The code is fit for indirect branch tracking and shadow stacks. */
.ifndef fastp_note_seen
.set fastp_note_seen, 1
.pushsection .note.gnu.property,"a",@note
.p2align 3
.long 4, 16, 5
.asciz "GNU"
.long 0xc0000002, 4, 3, 0
.popsection
.endif
